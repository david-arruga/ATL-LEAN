#!/usr/bin/env python3
"""Check local reader-guide links. This is not a Lean or mathematical verifier."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit

FILES = (
    'README.md', 'docs/READING_GUIDE.md', 'docs/RESULTS.md',
    'docs/VERIFY.md', 'docs/PROJECT_MAP.md',
    'docs/CHECKPOINT_2026_09_21_READER_GUIDE.md', 'docs/MAIN_INTEGRATION.md',
    'docs/thesis/README.md', 'docs/CONCEPTUAL_TOUR_RECORD.md',
    'Lean/README.md', 'docs/MODULE_INDEX.md', 'docs/SOURCE_LAYOUT.md',
    'CONTRIBUTING.md', 'CHANGELOG.md', 'docs/README.md',
    'docs/verification/2026-12-09.md',
    'docs/maintenance/RESEARCH_PRESENTATION_2026-12-09.md',
)


def headings(text: str) -> set[str]:
    slugs = set()
    for title in re.findall(r'^#{1,6}\s+(.+)$', text, re.MULTILINE):
        slug = re.sub(r'[^\w\- ]', '', title.lower()).replace(' ', '-')
        slugs.add(slug)
    return slugs


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    errors, links, hashes = [], 0, {}
    for name in FILES:
        source = root / name
        if not source.is_file():
            errors.append(f'Missing reader document: {name}')
            continue
        text = source.read_text(encoding='utf-8')
        hashes[name] = hashlib.sha256(source.read_bytes()).hexdigest()
        for command_path in re.findall(r'\blake env lean\s+([\w/]+\.lean)\b', text):
            if not (root / command_path).is_file():
                errors.append(f'{name}: missing source in direct Lean command: {command_path}')
        for raw in re.findall(r'\[[^\]\n]*\]\(([^\s)]+)\)', text):
            url = urlsplit(raw)
            if url.scheme or url.netloc:
                continue
            target = (source.parent / unquote(url.path)).resolve() if url.path else source
            links += 1
            if not target.is_relative_to(root) or not target.is_file():
                errors.append(f'{name}: missing or outside repository: {raw}')
                continue
            anchor = unquote(url.fragment)
            if not anchor:
                continue
            if target.suffix.lower() == '.pdf':
                if not re.fullmatch(r'page=[1-9][0-9]*', anchor):
                    errors.append(f'{name}: unsupported PDF fragment: {raw}')
                continue
            data = target.read_text(encoding='utf-8')
            line = re.fullmatch(r'L(\d+)(?:-L(\d+))?', anchor)
            if line:
                start, end = int(line.group(1)), int(line.group(2) or line.group(1))
                if not 1 <= start <= end <= len(data.splitlines()):
                    errors.append(f'{name}: invalid line anchor: {raw}')
            elif target.suffix == '.md' and anchor not in headings(data):
                errors.append(f'{name}: missing heading: {raw}')
    report = {
        'commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip(),
        'status': 'failed' if errors else 'passed', 'local_links_checked': links,
        'document_sha256': hashes, 'errors': errors,
        'scope': 'Local files and simple Markdown/source-line anchors only; not external URLs or theorem semantics.',
    }
    encoded = json.dumps(report, indent=2, ensure_ascii=False) + '\n'
    if args.output:
        out = args.output if args.output.is_absolute() else root / args.output
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(encoded, encoding='utf-8')
    print(encoded, end='')
    return 1 if errors else 0


if __name__ == '__main__':
    raise SystemExit(main())
