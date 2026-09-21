"""Test document attachment safeguards with synthetic bytes, not theorem proofs."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from attach_thesis_pdf import (install, PENDING_ACCESS, PENDING_HOME, PENDING_LINK,
                               READY_ACCESS, READY_HOME, READY_LINK)


class ThesisAttachmentTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name) / 'repo'
        (self.root / 'docs/thesis').mkdir(parents=True)
        self.data = b'%PDF-1.7\nsynthetic test fixture\n'
        self.source = Path(self.tmp.name) / 'input.pdf'
        self.source.write_bytes(self.data)
        self.target = self.root / 'docs/thesis/TESIS_REVISADA_v030.pdf'
        self.home = self.root / 'README.md'
        self.thesis = self.root / 'docs/thesis/README.md'
        self.home.write_text(PENDING_LINK + '\n' + PENDING_HOME)
        self.thesis.write_text(PENDING_ACCESS)
        self.manifest = self.root / 'docs/thesis/MANIFEST.json'
        self.manifest.write_text(json.dumps({'pdf': {
            'repository_path': 'docs/thesis/TESIS_REVISADA_v030.pdf',
            'bytes': len(self.data), 'sha256': hashlib.sha256(self.data).hexdigest()}}))

    def test_success_and_idempotence(self):
        self.assertEqual(len(install(self.root, self.source)), 3)
        self.assertEqual(self.target.read_bytes(), self.data)
        self.assertIn(READY_LINK, self.home.read_text())
        self.assertIn(READY_HOME, self.home.read_text())
        self.assertEqual(self.thesis.read_text(), READY_ACCESS)
        self.assertEqual(install(self.root, self.source), [])

    def test_wrong_digest_does_not_write(self):
        self.source.write_bytes(self.data.replace(b'fixture', b'changed'))
        with self.assertRaisesRegex(ValueError, 'SHA-256'):
            install(self.root, self.source)
        self.assertFalse(self.target.exists())
        self.assertIn(PENDING_LINK, self.home.read_text())

    def test_missing_file_does_not_write(self):
        with self.assertRaises(OSError):
            install(self.root, self.source.with_name('missing.pdf'))
        self.assertFalse(self.target.exists())

    def test_unexpected_markdown_does_not_write(self):
        self.thesis.write_text('Changed independently')
        with self.assertRaisesRegex(ValueError, 'documentation state'):
            install(self.root, self.source)
        self.assertFalse(self.target.exists())
        self.assertIn(PENDING_LINK, self.home.read_text())

    def test_refuses_overwriting_other_pdf(self):
        self.target.write_bytes(b'different')
        with self.assertRaisesRegex(ValueError, 'different file'):
            install(self.root, self.source)
        self.assertEqual(self.target.read_bytes(), b'different')

    def test_refuses_manifest_path_escape(self):
        m = json.loads(self.manifest.read_text())
        m['pdf']['repository_path'] = '../escaped.pdf'
        self.manifest.write_text(json.dumps(m))
        with self.assertRaisesRegex(ValueError, 'inside the repository'):
            install(self.root, self.source)
        self.assertFalse((self.root.parent / 'escaped.pdf').exists())


if __name__ == '__main__':
    unittest.main()
