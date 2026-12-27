#!/usr/bin/env python3
"""What the release workflow does that can be tried without GitHub.

  check TAG [PROGRAM]             stops unless the tag, lakefile.toml and `PROGRAM --version` agree
  pack PROGRAM PLATFORM FOLDER    writes FOLDER/matchmark-PLATFORM.tar.gz, which install.sh unpacks
"""
import argparse
from pathlib import Path
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parent.parent


def version():
    """The version, as `lakefile.toml` gives it."""
    text = (ROOT / 'lakefile.toml').read_text(encoding='utf-8')
    return re.search(r'^version = "(.+)"$', text, re.M).group(1)


def check(tag, program=None):
    wanted = version()
    if tag != f'v{wanted}':
        raise SystemExit(f'the tag is {tag}, but lakefile.toml has the version {wanted}: the tag has to be v{wanted}')
    if program:
        said = subprocess.run([str(program), '--version'], stdout=subprocess.PIPE, encoding='utf-8',
                              check=True).stdout.strip()
        if said.split()[:2] != ['matchmark', wanted]:
            raise SystemExit(f'lakefile.toml has the version {wanted}, but the program says: {said}')


def pack(program, platform, folder):
    """The program only needs the Lean that lean-toolchain names; everything else is built into it."""
    folder.mkdir(parents=True, exist_ok=True)
    with tarfile.open(folder / f'matchmark-{platform}.tar.gz', 'w:gz') as archive:
        for source, name, mode in [(program, 'matchmark', 0o755),
                                   (ROOT / 'lean-toolchain', 'lean-toolchain', 0o644),
                                   (ROOT / 'LICENSE', 'LICENSE', 0o644)]:
            info = archive.gettarinfo(str(source), f'matchmark/{name}')
            info.mode, info.uid, info.gid, info.uname, info.gname = mode, 0, 0, '', ''
            with open(source, 'rb') as content:
                archive.addfile(info, content)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    subs = parser.add_subparsers(dest='action', required=True)
    checking = subs.add_parser('check')
    checking.add_argument('tag')
    checking.add_argument('program', nargs='?', type=Path)
    packing = subs.add_parser('pack')
    packing.add_argument('program', type=Path)
    packing.add_argument('platform')
    packing.add_argument('folder', type=Path)
    args = parser.parse_args()
    if args.action == 'check':
        check(args.tag, args.program and args.program.resolve())
    else:
        pack(args.program, args.platform, args.folder)


if __name__ == '__main__':
    main()
