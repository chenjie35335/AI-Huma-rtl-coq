"""Focused snapshot integrity regressions using a temporary source tree."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from huma_freeze import copy_snapshot


def line(path, name):
    return f'{sha256(path.read_bytes()).hexdigest()}  {name}\n'


class FreezeTests(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name).resolve()
        (self.root/'proof').mkdir()
        (self.root/'validation').mkdir()
        self.src = self.root/'proof/A.v'
        self.vo = self.root/'proof/A.vo'
        self.art = self.root/'validation/artifacts.sha256'
        self.man = self.root/'full.validate.sha256'
        self.checker = self.root/'rocqchk'
        self.src.write_text('source')
        self.vo.write_text('compiled')
        self.checker.write_text('checker')
        for name in ('_CoqProject.full', 'inputs.list'):
            (self.root/name).write_text('proof/A.v\n')
        self.art.write_text(line(self.checker, self.checker) + line(self.vo, 'proof/A.vo'))
        self.man.write_text(line(self.src, 'proof/A.v'))

    def reject(self, path, change):
        path.write_text(change(path.read_text()))
        self.man.touch()
        with patch('shutil.which', return_value=str(self.checker)), self.assertRaises(ValueError):
            copy_snapshot(self.root, self.root/'output')
        self.assertFalse((self.root/'output').exists())

    def test_wrong_vo(self):
        self.reject(self.vo, lambda x: x+'x')

    def test_wrong_source(self):
        self.reject(self.src, lambda x: x+'x')

    def test_wrong_checker(self):
        self.reject(self.checker, lambda x: x+'x')

    def test_duplicate(self):
        self.reject(self.art, lambda x: x+x)

    def test_missing(self):
        self.reject(self.art, lambda x: x.splitlines()[0]+'\n')

    def test_added(self):
        self.reject(self.art, lambda x: x+line(self.vo, 'proof/B.vo'))

    def test_wrong_build_inputs(self):
        self.reject(self.root/'inputs.list', lambda x: x+'proof/B.v\n')

    def test_wrong_project(self):
        self.reject(self.root/'_CoqProject.full', lambda x: x+'proof/B.v\n')


if __name__ == '__main__':
    unittest.main()
