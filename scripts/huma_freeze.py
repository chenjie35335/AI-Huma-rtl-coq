#!/usr/bin/env python3
"""Copy the last validated full Rocq tree to a private, immutable import path.

Run from the project root, e.g. python3 scripts/huma_freeze.py join80
Load scripts/huma_rocq9.sh first. In your own scratch directory, source
the resulting env.sh and compile with rocq compile "${args[@]}" -Q . Huma X.v.
A frozen tree is for exploratory builds. Use huma_prove.sh validate for release.
"""
import argparse
import fcntl
import hashlib
from pathlib import Path
import re
import shutil
import tempfile

ENV = '''# Source after scripts/huma_rocq9.sh. Later -Q mappings override these.
frozen_root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
args=(
    -R "$frozen_root/VerilRocq/dep/coqutil/src/coqutil" coqutil
    -R "$frozen_root/VerilRocq/src" Pfv
    -Q "$frozen_root/verification/checker" ''
    -Q "$frozen_root/verification/gpr" HumaGprSelect
    -Q "$frozen_root/verification/dut" HumaDut
    -Q "$frozen_root/verification/ptw" HumaPtw
    -Q "$frozen_root/proof" Huma
)
'''


def copy_snapshot(check, dest):
    manifest = check / 'full.validate.sha256'
    stamp = manifest.stat().st_mtime_ns
    paths = {}
    for line in manifest.read_text().splitlines():
        digest, sep, name = line.partition('  ')
        if (not sep or not re.fullmatch('[0-9a-f]{64}', digest)
                or not re.fullmatch(r'(VerilRocq|verification|proof)/[\w./-]+\.v', name)
                or '..' in Path(name).parts or name in paths):
            raise ValueError(f'Invalid manifest entry {name!r}')
        paths[name] = digest
    expected = [x.removeprefix('build/') for x in (check / 'inputs.list').read_text().splitlines()]
    if not paths or list(paths) != expected:
        raise ValueError('Manifest differs from build inputs. Complete full validation first.')
    # Load fragments in _CoqProject.full never have separate .vo files.
    fragments = {'verification/checker/CheckerWithAction_Notation.v',
                 'verification/checker/RiscvTrans_Notation.v'}
    project = [line for line in (check/'_CoqProject.full').read_text().splitlines()
               if line.endswith('.v')]
    if project != [name for name in paths if name not in fragments]:
        raise ValueError('_CoqProject.full differs from the source manifest.')
    checker = shutil.which('rocqchk')
    if not checker:
        raise ValueError('Source scripts/huma_rocq9.sh before freezing.')
    artifacts = check/'validation/artifacts.sha256'
    if artifacts.stat().st_mtime_ns > stamp:
        raise ValueError('Kernel replay is newer than full validation.')
    compiled = {}
    for line in artifacts.read_text().splitlines():
        digest, sep, name = line.partition('  ')
        if not sep or not re.fullmatch('[0-9a-f]{64}', digest) or name in compiled:
            raise ValueError(f'Invalid artifact manifest entry {name!r}')
        compiled[name] = digest
    if compiled.pop(checker, None) != hashlib.sha256(Path(checker).read_bytes()).hexdigest():
        raise ValueError('Kernel checker differs from the validated build.')
    if set(compiled) != {name + 'o' for name in project}:
        raise ValueError('Kernel artifacts differ from the source manifest.')
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent, prefix='.freeze-') as tmp:
        tree = Path(tmp) / 'tree'
        hashes = []
        for name, digest in paths.items():
            for rel in ([name] if name in fragments else [name, name + 'o']):
                src = check / rel
                target = tree / rel
                if not src.is_file() or src.resolve() != src or src.stat().st_mtime_ns > stamp:
                    raise ValueError(f'Invalid or unvalidated file {src}')
                data = src.read_bytes()
                actual = hashlib.sha256(data).hexdigest()
                if not data or actual != (digest if rel == name else compiled[rel]):
                    raise ValueError(f'Empty or changed file {src}')
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                hashes.append(f'{actual}  {rel}\n')
        (tree/'env.sh').write_text(ENV)
        shutil.copyfile(manifest, tree/manifest.name)
        shutil.copyfile(artifacts, tree/artifacts.name)
        (tree/'snapshot.sha256').write_text(''.join(hashes))
        for path in tree.rglob('*'):
            if path.is_file():
                path.chmod(0o444)
        if dest.exists():
            raise FileExistsError(dest)
        tree.rename(dest)
        for path in dest.rglob('*'):
            if path.is_dir():
                path.chmod(0o555)
        dest.chmod(0o555)
    return len(paths.keys() - fragments)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name', help='New directory name under build/rocq9/snapshots')
    parser.add_argument('--wait', action='store_true', help='Wait for a running official build')
    opt = parser.parse_args()
    if not re.fullmatch(r'[A-Za-z0-9][\w.-]*', opt.name):
        parser.error('Provide one directory name.')
    base = Path('build/rocq9').resolve()
    check = base / 'check'
    dest = base / 'snapshots' / opt.name
    if dest.exists():
        parser.error(f'Destination already exists: {dest}')
    with (check/'.lock').open('rb') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_SH | (0 if opt.wait else fcntl.LOCK_NB))
        except BlockingIOError:
            parser.error('Official build running. Use --wait to queue a snapshot.')
        count = copy_snapshot(check, dest)
    print(f'Frozen {count} modules in {dest}')


if __name__ == '__main__':
    main()
