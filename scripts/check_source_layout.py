#!/usr/bin/env python3
"""Check the main consolidation against its recorded source baseline.

This checks preservation and build-target coverage, NOT theorem truth. Run it
from a complete Git clone; Lean and the selected axiom reports are separate.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

BASELINE = '272dca42d5b1b781bb01e5ba917e5d4f4b001ce6'
RETIRED = frozenset({'Centraltheorem2.lean', 'LTLtoAutomata.lean'})


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(['git', *args], cwd=root)


def targets(text: str) -> list[str]:
    match = re.search(r'^defaultTargets\s*=\s*\[([^]]*)\]', text, re.M | re.S)
    if not match:
        raise ValueError('Missing defaultTargets in lakefile.toml')
    return re.findall(r'"([^"\n]+)"', match.group(1))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    report = {'status': 'failed', 'baseline': BASELINE, 'errors': [],
              'scope': 'Source preservation, retired modules and target coverage; not a kernel or axiom audit.'}
    errors = report['errors']
    try:
        report['commit'] = git(root, 'rev-parse', 'HEAD').decode().strip()
        before = {p for p in git(root, 'ls-tree', '-r', '--name-only', BASELINE).decode().splitlines()
                  if p.endswith('.lean')}
        now = {p for p in git(root, 'ls-files', '*.lean').decode().splitlines()}
        if not RETIRED <= before:
            errors.append('Recorded baseline does not contain the two expected retired files')
        if before - now != RETIRED:
            errors.append(f'Unexpected removed Lean files: {sorted(before - now)}')
        if now - before:
            errors.append(f'Unexpected new Lean files in a source-preserving consolidation: {sorted(now - before)}')
        hashes = {}
        for name in sorted(now & before):
            previous = git(root, 'show', f'{BASELINE}:{name}')
            current = (root / name).read_bytes()
            if current != previous:
                errors.append(f'Retained Lean source changed: {name}')
            hashes[name] = hashlib.sha256(current).hexdigest()
        for name in RETIRED:
            if (root / name).exists():
                errors.append(f'Retired module remains on disk: {name}')
        original_config = git(root, 'show', f'{BASELINE}:lakefile.toml').decode()
        current_config = (root / 'lakefile.toml').read_text()
        old_targets, new_targets = targets(original_config), targets(current_config)
        expected = [x for x in old_targets if x + '.lean' not in RETIRED]
        if new_targets != expected:
            errors.append('Default targets must preserve the previous ordered list, excluding only the retired modules')
        libraries = re.findall(r'^\[\[lean_lib\]\]\s*\nname\s*=\s*"([^"]+)"', current_config, re.M)
        if libraries != expected:
            errors.append('Library declarations differ from the expected active targets')
        root_modules = {Path(p).stem for p in now if '/' not in p}
        if set(new_targets) != root_modules:
            errors.append('Every retained root Lean module must remain a default target')
        for name in ('lean-toolchain', 'lake-manifest.json'):
            if (root / name).read_bytes() != git(root, 'show', f'{BASELINE}:{name}'):
                errors.append(f'Dependency pin changed: {name}')
        report.update(retired_modules=sorted(RETIRED), retained_lean_count=len(hashes),
                      active_targets=new_targets, source_sha256=hashes,
                      dependency_pins_unchanged=not any('Dependency pin' in x for x in errors))
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        errors.append(str(exc))
    report['status'] = 'failed' if errors else 'passed'
    out = args.output if args.output.is_absolute() else root / args.output
    out.parent.mkdir(parents=True, exist_ok=True)
    encoded = json.dumps(report, indent=2, ensure_ascii=False) + '\n'
    out.write_text(encoded, encoding='utf-8')
    print(encoded, end='')
    return 1 if errors else 0


if __name__ == '__main__':
    raise SystemExit(main())
