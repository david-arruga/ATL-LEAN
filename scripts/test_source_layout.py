"""Checks of the migration helper; these are not mathematical proof tests."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from check_source_layout import code_only, imports, module_inventory, module_index, targets


class LayoutTests(unittest.TestCase):
    def test_nested_comments_do_not_create_imports(self):
        text = 'import CGS\n/- outer\nimport Missing\n/- nested axiom bad -/\n-/\nimport ATL\n'
        self.assertEqual(imports(text), ['CGS', 'ATL'])

    def test_strings_and_line_comments_are_masked(self):
        text = 'def label := "sorry \\" axiom" -- admit\nimport Mathlib.Data.Finite.Defs\n'
        self.assertNotIn('sorry', code_only(text))
        self.assertEqual(imports(text), ['Mathlib.Data.Finite.Defs'])

    def test_line_positions_and_real_code_are_preserved(self):
        text = '/-\nsorry\n-/\naxiom bad : False\n'
        masked = code_only(text)
        self.assertEqual(masked.count('\n'), text.count('\n'))
        self.assertIn('axiom bad', masked)

    def test_unclosed_comment_is_refused(self):
        with self.assertRaises(ValueError):
            code_only('import CGS\n/- not closed')

    def test_ordered_targets(self):
        self.assertEqual(targets('name = "X"\ndefaultTargets = ["B", "A"]\n'), ['B','A'])

    def test_inventory_resolves_local_and_external_imports(self):
        with TemporaryDirectory() as d:
            root=Path(d); (root/'Lean').mkdir()
            (root/'Lean/A.lean').write_text('import Mathlib.Data.Finite.Defs\n')
            (root/'Lean/B.lean').write_text('import A\n')
            inv=module_inventory(root, {'Lean/A.lean','Lean/B.lean'})
            self.assertEqual(inv['B']['local_imports'], ['A'])
            self.assertEqual(inv['A']['external_imports'], ['Mathlib.Data.Finite.Defs'])
            self.assertIn('(../Lean/B.lean)', module_index(inv))

    def test_unknown_project_import_is_refused(self):
        with TemporaryDirectory() as d:
            root=Path(d); (root/'Lean').mkdir()
            (root/'Lean/A.lean').write_text('import MissingProof\n')
            with self.assertRaises(ValueError):
                module_inventory(root, {'Lean/A.lean'})


if __name__ == '__main__':
    unittest.main()
