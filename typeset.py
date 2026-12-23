"""Rebuild the preprint, acquiring the official JMLR style if necessary."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
from urllib.request import urlopen

from build import STYLE_SHA, STYLE_URL, verify_style


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--style-only', action='store_true',
                        help='Obtain and check the pinned style, then stop.')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    path = folder / 'jmlr2e.sty'
    if not path.exists():
        with urlopen(STYLE_URL, timeout=45) as response:
            data = response.read()
        if hashlib.sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit('The official style failed its SHA-256 check.')
        with path.open('xb') as handle:
            handle.write(data)
    verify_style(folder)
    print('Verified jmlr2e.sty', STYLE_SHA, flush=True)
    if not args.style_only:
        subprocess.run([sys.executable, '-B', 'build.py'], cwd=folder, check=True)


if __name__ == '__main__':
    main()
