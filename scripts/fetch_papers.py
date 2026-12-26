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
    "1303.5040": 3,
    "1305.3765": 2,
    "1310.2603": 2,
    "1310.4118": 1,
    "1404.6509": 2,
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
    "1601.06354": 1,
    "1606.00608": 4,
    "1607.03656": 2,
    "1607.05277": 2,
    "1607.08115": 1,
    "1607.08121": 2,
    "1611.00705": 2,
    "1611.01458": 1,
    "1611.04791": 1,
    "1702.00798": 3,
    "1702.05492": 3,
    "1706.07329": 2,
    "1707.06434": 2,
    "1708.00362": 2,
    "1710.11013": 2,
    "1804.02082": 1,
    "1804.04964": 1,
    "1805.05190": 2,
    "1805.05347": 2,
    "1805.07168": 1,
    "1810.12838": 2,
    "1811.04899": 1,
    "1905.00652": 2,
    "1910.03584": 3,
    "1910.06341": 2,
    "1911.00003": 1,
    "1912.04300": 3,
    "1912.08854": 3,
    "1912.12102": 2,
    "2001.00024": 1,
    "2004.00096": 3,
    "2004.07248": 2,
    "2004.07254": 2,
    "2005.12688": 1,
    "2006.10038": 2,
    "2006.16248": 2,
    "2007.00668": 2,
    "2007.11630": 1,
    "2008.00882": 2,
    "2009.07848": 1,
    "2010.00009": 1,
    "2011.10055": 1,
    "2011.12127": 2,
    "2104.07040": 1,
    "2104.08170": 1,
    "2106.09032": 1,
    "2108.02203": 2,
    "2108.10324": 2,
    "2110.06942": 2,
    "2110.08041": 1,
    "2111.02427": 2,
    "2202.03451": 3,
    "2203.01338": 3,
    "2204.01740": 1,
    "2204.13709": 1,
    "2206.08909": 2,
    "2208.13800": 3,
    "2209.03109": 3,
    "2209.07355": 2,
    "2210.02469": 1,
    "2210.15607": 2,
    "2211.01380": 2,
    "2211.10935": 1,
    "2304.04792": 2,
    "2304.05916": 1,
    "2305.07012": 3,
    "2307.01993": 1,
    "2308.00738": 2,
    "2311.06773": 1,
    "2403.14656": 1,
    "2404.07825": 2,
    "2404.16454": 2,
    "2405.08273": 2,
    "2405.18504": 3,
    "2406.19386": 3,
    "2409.04395": 2,
    "2409.15943": 2,
    "2410.18947": 2,
    "2501.13930": 1,
    "2502.20257": 2,
    "2503.09452": 2,
    "2505.18143": 1,
    "2508.03802": 1,
    "2510.12800": 3,
    "2602.10205": 1,
    "2603.03062": 1,
    "2604.12907": 1,
    "2604.15820": 1,
    "2607.09580": 1,
    "2610.35286": 1,
    "2611.19470": 1,
    "2611.39042": 1,
    "2612.27851": 1,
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
