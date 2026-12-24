#!/usr/bin/env python3
"""Download the arXiv sources listed in ``Papers/NOTICE.md`` into ``Papers/``.

The sources are not redistributed with this repository (see the notice). This
script fetches each paper at the pinned version, so that docstrings citing a
source by line range refer to a fixed file.

    python3 scripts/fetch_papers.py            # all papers
    python3 scripts/fetch_papers.py 1409.3085  # selected papers

The archives are untrusted input: they are unpacked with the ``data`` filter of
``tarfile``, which refuses absolute paths, parent-directory components, links
that leave the destination, and device files.
"""

from __future__ import annotations

import argparse
import gzip
import io
import shutil
import sys
import tarfile
import time
import urllib.request
from pathlib import Path

# arXiv identifier -> pinned version.
PAPERS: dict[str, int] = {
    "1105.0675": 1,
    "1205.5440": 1,
    "1303.5040": 3,
    "1305.3765": 2,
    "1407.1025": 2,
    "1409.3085": 2,
    "1503.02312": 2,
    "1505.04441": 3,
    "1507.08837": 2,
    "1509.05386": 3,
    "1511.08426": 2,
    "1607.05277": 2,
    "1607.08115": 1,
    "1607.08121": 2,
    "1707.06434": 2,
    "1708.00362": 2,
    "1710.11013": 2,
    "1804.02082": 1,
    "1805.05190": 2,
    "1805.05347": 2,
    "1905.00652": 2,
    "1910.03584": 3,
    "1912.08854": 3,
    "2005.12688": 1,
    "2006.16248": 2,
    "2007.00668": 2,
    "2110.06942": 2,
    "2204.13709": 1,
    "2206.08909": 2,
    "2209.07355": 2,
    "2410.18947": 2,
    "gr-qc/9411007": 1,
}

USER_AGENT = "arxiv-source-fetch/1.0"
DELAY_SECONDS = 3.0


def fetch(identifier: str, version: int) -> bytes:
    url = f"https://arxiv.org/e-print/{identifier}v{version}"
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(request, timeout=120) as response:
        return response.read()


def unpack(payload: bytes, destination: Path) -> None:
    """Unpack an arXiv source payload: a gzipped tar archive or one gzipped file."""
    if destination.exists():
        shutil.rmtree(destination)
    destination.mkdir(parents=True)
    try:
        with tarfile.open(fileobj=io.BytesIO(payload), mode="r:gz") as archive:
            archive.extractall(destination, filter="data")
        return
    except tarfile.ReadError:
        pass
    try:
        text = gzip.decompress(payload)
    except gzip.BadGzipFile:
        text = payload
    (destination / "main.tex").write_bytes(text)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("identifiers", nargs="*", help="arXiv identifiers (default: all)")
    parser.add_argument(
        "--dest",
        type=Path,
        default=Path(__file__).resolve().parent.parent / "Papers",
        help="destination directory (default: Papers/ of this repository)",
    )
    arguments = parser.parse_args()

    unknown = [i for i in arguments.identifiers if i not in PAPERS]
    if unknown:
        parser.error(f"not in the pinned list: {', '.join(unknown)}")
    selected = arguments.identifiers or sorted(PAPERS)

    for index, identifier in enumerate(selected):
        if index:
            time.sleep(DELAY_SECONDS)
        version = PAPERS[identifier]
        print(f"arXiv:{identifier}v{version}", flush=True)
        unpack(fetch(identifier, version), arguments.dest / identifier)
    return 0


if __name__ == "__main__":
    sys.exit(main())
