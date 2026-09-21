#!/usr/bin/env python3
"""Install the exact separately delivered thesis PDF and enable its reader links.

This local file operation never commits, pushes, changes permissions, or edits
Lean files. It is a document-identity check, not formal proof verification.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import sys

PENDING_ACCESS = ('The reference PDF has been delivered separately. **Its attachment to this '
                  'repository is still pending; this page is a reading map, not a PDF download.** '
                  'No temporary conversation URL or link to a nonexistent repository PDF is used. '
                  'Once the exact PDF is installed, it belongs at `docs/thesis/TESIS_REVISADA_v030.pdf`.')
READY_ACCESS = ('[**Open the thesis PDF — research revision v0.30**](TESIS_REVISADA_v030.pdf). '
                'The file is the exact separately delivered edition identified below. '
                'It is now included in this repository at `docs/thesis/TESIS_REVISADA_v030.pdf`.')
PENDING_HOME = ('The thesis page identifies the 136-page research revision and its page references; '
                'hosting its PDF in the repository is still pending.')
READY_HOME = ('The exact 136-page research revision v0.30 is included in `docs/thesis/`, '
              'with a page-by-page reading map and a recorded SHA-256.')
PENDING_LINK = '[**Thesis v0.30 and reading map**](docs/thesis/README.md)'
READY_LINK = '[**Read the thesis PDF**](docs/thesis/TESIS_REVISADA_v030.pdf)'


def replace_once(text: str, before: str, after: str, name: str) -> str:
    if before not in text and text.count(after) == 1:
        return text
    if text.count(before) != 1 or after in text:
        raise ValueError(f'{name}: unexpected documentation state; review before changing links')
    return text.replace(before, after, 1)


def install(root: Path, source: Path) -> list[str]:
    root = root.resolve()
    manifest = json.loads((root / 'docs/thesis/MANIFEST.json').read_text(encoding='utf-8'))
    expected = manifest['pdf']
    target = (root / expected['repository_path']).resolve()
    if not target.is_relative_to(root) or target.suffix.lower() != '.pdf':
        raise ValueError('Manifest PDF path must remain inside the repository')
    data = source.read_bytes()
    if not data.startswith(b'%PDF-') or len(data) != expected['bytes']:
        raise ValueError('Wrong PDF format or byte count; no files changed')
    if hashlib.sha256(data).hexdigest() != expected['sha256']:
        raise ValueError('PDF SHA-256 differs from the versioned thesis; no files changed')
    if target.exists() and target.read_bytes() != data:
        raise ValueError('The destination already contains a different file; no files changed')
    home = root / 'README.md'
    thesis = root / 'docs/thesis/README.md'
    old_home, old_thesis = home.read_text(encoding='utf-8'), thesis.read_text(encoding='utf-8')
    new_home = replace_once(old_home, PENDING_LINK, READY_LINK, 'README link')
    new_home = replace_once(new_home, PENDING_HOME, READY_HOME, 'README access note')
    new_thesis = replace_once(old_thesis, PENDING_ACCESS, READY_ACCESS, 'Thesis access note')
    # Validate the complete plan before writing any file.
    changed: list[str] = []
    if not target.exists():
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        changed.append(target.relative_to(root).as_posix())
    for path, old, new in ((home, old_home, new_home), (thesis, old_thesis, new_thesis)):
        if old != new:
            path.write_text(new, encoding='utf-8')
            changed.append(path.relative_to(root).as_posix())
    return changed


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pdf', type=Path, help='The original TESIS_REVISADA_v030.pdf')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    try:
        changed = install(root, args.pdf)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f'Installation refused: {exc}', file=sys.stderr)
        return 1
    print('Exact thesis PDF verified. Local files changed:' if changed else
          'Exact thesis PDF and links are already installed; no changes.')
    for name in changed:
        print(f'  {name}')
    print('No commit or push was performed. Review the diff before committing these files.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
