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
    "1001.3807": 3,
    "1105.0675": 1,
    "1204.6574": 2,
    "1205.5440": 1,
    "1208.4299": 2,
    "1211.2241": 2,
    "1211.6947": 3,
    "1112.1855": 2,
    "1112.3588": 1,
    "1501.06706": 1,
    "1810.00853": 1,
    "2111.01001": 1,
    "1303.5040": 3,
    "1305.3765": 2,
    "1310.4118": 1,
    "1407.1025": 2,
    "1407.4995": 2,
    "1409.3085": 2,
    "1412.0596": 1,
    "1412.5604": 3,
    "1503.02312": 2,
    "1505.00279": 1,
    "1505.04441": 3,
    "1507.08837": 2,
    "1509.05386": 3,
    "1511.00794": 2,
    "1511.08426": 2,
    "1606.00608": 4,
    "1607.03656": 2,
    "1607.05277": 2,
    "1607.08115": 1,
    "1607.08121": 2,
    "1611.00705": 2,
    "1611.01458": 1,
    "1611.04791": 1,
    "1702.05492": 3,
    "1706.07329": 2,
    "1707.06434": 2,
    "1708.00362": 2,
    "1710.11013": 2,
    "1804.02082": 1,
    "1804.04964": 1,
    "1805.05190": 2,
    "1805.05347": 2,
    "1810.12838": 2,
    "1811.04899": 1,
    "1905.00652": 2,
    "1910.03584": 3,
    "1911.00003": 1,
    "1912.08854": 3,
    "2005.12688": 1,
    "2006.10038": 2,
    "2006.16248": 2,
    "2007.00668": 2,
    "2007.11630": 1,
    "2008.00882": 2,
    "2011.12127": 2,
    "2104.08170": 1,
    "2110.06942": 2,
    "1410.0235": 1,
    "1710.11101": 4,
    "2110.00968": 2,
    "2112.02090": 1,
    "2204.13709": 1,
    "2206.08909": 2,
    "2104.00025": 2,
    "2107.01166": 2,
    "2209.07355": 2,
    "2304.02322": 2,
    "2304.05916": 1,
    "2311.15926": 1,
    "2410.18947": 2,
    "2502.20257": 2,
    "2503.03397": 1,
    "2503.11480": 2,
    "2505.02553": 3,
    "2506.00755": 4,
    "2506.16559": 1,
    "2602.22515": 1,
    "2602.23213": 3,
    "2603.29091": 3,
    "2610.35286": 1,
    "2611.11534": 1,
    "2611.39042": 1,
    "gr-qc/9411007": 1,
    "hep-lat/0012014": 1,
    "hep-lat/0001011": 5,
    "hep-lat/0701004": 2,
    "hep-lat/9604002": 1,
    "math-ph/9909007": 2,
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
