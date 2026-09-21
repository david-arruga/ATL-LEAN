#!/usr/bin/env python3
"""Check the source-directory migration against the verified pre-move snapshot.

This checks byte preservation, target/import coverage and a lexical absence of
proof placeholders. It is NOT a Lean parser, theorem prover or independent
kernel audit. The normal Lean builds and transitive axiom reports remain required.
Use a complete Git clone: the recorded baseline must exist in its history.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

BASELINE = '9da8f6e8683b32242651eb253c3bb13613259be1'
SOURCE_DIR = 'Lean'
RETIRED = frozenset({'Centraltheorem2.lean', 'LTLtoAutomata.lean'})
INSPECTIONS = frozenset({'Verification.Compilation', 'Verification.FiniteDecision'})


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(['git', *args], cwd=root)


def targets(text: str) -> list[str]:
    match = re.search(r'^defaultTargets\s*=\s*\[([^]]*)\]', text, re.M | re.S)
    if not match:
        raise ValueError('Missing defaultTargets in lakefile.toml')
    return re.findall(r'"([^"\n]+)"', match.group(1))


def code_only(text: str) -> str:
    """Mask nested block comments, line comments and ordinary quoted strings.

    Preserves line positions for diagnostics. This deliberately small lexical
    check complements, never replaces, elaboration and #print axioms in Lean.
    """
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1; out.append('  '); i += 2
            elif text.startswith('-/', i):
                depth -= 1; out.append('  '); i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif quoted:
            if text[i] == '\\' and i + 1 < len(text):
                out.extend('\n' if c == '\n' else ' ' for c in text[i:i+2]); i += 2
            else:
                if text[i] == '"': quoted = False
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i):
            depth = 1; out.append('  '); i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            if end < 0: end = len(text)
            out.append(' ' * (end-i)); i = end
        elif text[i] == '"':
            quoted = True; out.append(' '); i += 1
        else:
            out.append(text[i]); i += 1
    if depth or quoted:
        raise ValueError('Unclosed comment or string in lexical scan')
    return ''.join(out)


def imports(text: str) -> list[str]:
    result = []
    for match in re.finditer(r'^\s*(?:public\s+)?import\s+([^\n]+)', code_only(text), re.M):
        result.extend(match.group(1).split())
    return result


def module_inventory(root: Path, paths: set[str]) -> dict[str, dict]:
    modules = {Path(p).relative_to(SOURCE_DIR).with_suffix('').as_posix().replace('/', '.'): p for p in paths}
    result = {}
    for mod, path in sorted(modules.items()):
        imps = imports((root / path).read_text(encoding='utf-8'))
        external = [i for i in imps if i not in modules]
        unresolved = [i for i in external if i.split('.')[0] not in {'Init', 'Lean', 'Std', 'Mathlib'}]
        if unresolved:
            raise ValueError(f'{path}: unresolved project imports {unresolved}')
        result[mod] = {'path': path, 'local_imports': [i for i in imps if i in modules],
                       'external_imports': external,
                       'role': 'inspection' if mod in INSPECTIONS else 'library'}
    return result


def module_index(modules: dict[str, dict]) -> str:
    header = '''# Complete Lean module index

[Home](../README.md) · [Conceptual tour](READING_GUIDE.md) · [Results](RESULTS.md) · [Module map](PROJECT_MAP.md) · [Verify](VERIFY.md)

All project Lean source files are under `Lean/`. Logical module and theorem names
are unchanged: `import ATLCompilation` still imports `Lean/ATLCompilation.lean`.
The 72 library modules below are explicit default Lake targets. The two
`Verification.*` files are inspection entry points executed by the reader checker.
External imports come from the pinned Lean toolchain or mathlib dependencies;
these are installed by Lake, not missing project scripts.

For a mathematical question, first use [the conceptual map](PROJECT_MAP.md) and
[the statement inventory](RESULTS.md). This exhaustive path/import index is for
locating every file, following dependencies or giving another reader or assistant
a navigable source snapshot. It is not a promise that an AI will read or correctly
interpret every file. Proof checking and reading hypotheses remain necessary.

This table is generated and checked by `scripts/check_source_layout.py` against
actual imports, ignoring comments and ordinary strings. Historical checkpoints
refer to the paths valid at their recorded commits; current paths are below.

| Logical module | Source file | Direct project imports |
|---|---|---|
'''
    rows = []
    for mod, entry in sorted(modules.items()):
        names = ', '.join(f'`{name}`' for name in entry['local_imports']) or '—'
        rows.append(f"| `{mod}` | [{entry['path']}](../{entry['path']}) | {names} |")
    return header + '\n'.join(rows) + '\n'


def collect(root: Path, baseline: str = BASELINE) -> dict:
    report = {'status': 'failed', 'baseline': baseline, 'source_directory': SOURCE_DIR,
              'errors': [], 'scope': 'Source bytes, layout, imports, targets and lexical scan; not theorem truth or an independent kernel audit.'}
    errors = report['errors']
    try:
        report['commit'] = git(root, 'rev-parse', 'HEAD').decode().strip()
        before = {p for p in git(root, 'ls-tree', '-r', '--name-only', baseline).decode().splitlines() if p.endswith('.lean')}
        now = set(git(root, 'ls-files', '*.lean').decode().splitlines())
        expected = {f'{SOURCE_DIR}/{p}' for p in before}
        if not before or len(before) != 74:
            errors.append('The pre-move baseline must contain exactly 74 Lean files')
        if now != expected:
            errors.append(f'Path coverage mismatch: missing={sorted(expected-now)}, unexpected={sorted(now-expected)}')
        hashes, mapping, changed = {}, {}, []
        for name in sorted(before):
            destination = f'{SOURCE_DIR}/{name}'
            current = root / destination
            if not current.is_file() or current.is_symlink():
                errors.append(f'Missing or symlinked source: {destination}'); continue
            previous = git(root, 'show', f'{baseline}:{name}')
            data = current.read_bytes()
            if data != previous:
                changed.append(destination)
                errors.append(f'Lean contents changed: {destination}')
            hashes[destination] = hashlib.sha256(data).hexdigest()
            mapping[name] = destination
        for name in RETIRED:
            if any((root / prefix / name).exists() for prefix in ('', SOURCE_DIR)):
                errors.append(f'Retired module remains on disk: {name}')
        original_config = git(root, 'show', f'{baseline}:lakefile.toml').decode()
        current_config = (root / 'lakefile.toml').read_text(encoding='utf-8')
        src_line = 'srcDir = "Lean"\n'
        if current_config.count(src_line) != 1 or current_config.replace(src_line, '', 1) != original_config:
            errors.append('Lake config must differ only by package srcDir = "Lean"')
        ordered = targets(current_config)
        libraries = re.findall(r'^\[\[lean_lib\]\]\s*\nname\s*=\s*"([^"]+)"', current_config, re.M)
        modules = module_inventory(root, now) if now == expected else {}
        if libraries != ordered or len(set(ordered)) != len(ordered):
            errors.append('Library/default target coverage or ordering differs')
        if modules and set(ordered) | INSPECTIONS != set(modules):
            errors.append('Every Lean file must be a default library target or a named reader inspection')
        old_launcher = git(root, 'show', f'{baseline}:scripts/verify_claims.py').decode()
        expected_launcher = old_launcher.replace('"Verification/Compilation.lean"', '"Lean/Verification/Compilation.lean"').replace('"Verification/FiniteDecision.lean"', '"Lean/Verification/FiniteDecision.lean"')
        if (root / 'scripts/verify_claims.py').read_text(encoding='utf-8') != expected_launcher:
            errors.append('The theorem checker must change only its two inspection-file paths')
        for name in ('lean-toolchain', 'lake-manifest.json'):
            if (root / name).read_bytes() != git(root, 'show', f'{baseline}:{name}'):
                errors.append(f'Dependency pin changed: {name}')
        markers = []
        for path in sorted(now & expected):
            masked = code_only((root / path).read_text(encoding='utf-8'))
            for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|native_decide)\b', masked):
                markers.append({'path': path, 'line': masked.count('\n',0,m.start())+1, 'token': m.group()})
        if markers: errors.append('Found proof-placeholder/axiom tokens; inspect lexical findings')
        if modules and (root / 'docs/MODULE_INDEX.md').read_text(encoding='utf-8') != module_index(modules):
            errors.append('docs/MODULE_INDEX.md does not match the actual module inventory')
        report.update(retained_lean_count=len(hashes), byte_identical_retained_lean_count=len(hashes)-len(changed),
                      source_sha256=hashes, path_mapping=mapping, active_targets=ordered,
                      inspection_modules=sorted(INSPECTIONS), modules=modules,
                      lexical_findings=markers, dependency_pins_unchanged=not any('Dependency pin' in x for x in errors))
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        errors.append(str(exc))
    report['status'] = 'failed' if errors else 'passed'
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    report = collect(root)
    out = args.output if args.output.is_absolute() else root / args.output
    out.parent.mkdir(parents=True, exist_ok=True)
    encoded = json.dumps(report, indent=2, ensure_ascii=False) + '\n'
    out.write_text(encoded, encoding='utf-8')
    print(encoded, end='')
    return 0 if report['status'] == 'passed' else 1


if __name__ == '__main__':
    raise SystemExit(main())
