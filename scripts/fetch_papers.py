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
    "0704.3906": 2,
    "0705.2629": 3,
    "0712.3820": 2,
    "0910.1890": 1,
    "1001.0344": 1,
    "1001.3807": 3,
    "1008.5146": 1,
    "1011.6072": 2,
    "1101.1621": 4,
    "1105.0675": 1,
    "1108.1699": 2,
    "1108.2712": 1,
    "1204.6574": 2,
    "1205.5440": 1,
    "1206.6900": 2,
    "1208.4299": 2,
    "1211.0407": 2,
    "1211.2241": 2,
    "1211.7322": 1,
    "1303.5040": 3,
    "1304.5931": 3,
    "1305.3765": 2,
    "1307.1416": 2,
    "1310.4118": 1,
    "1310.6645": 2,
    "1312.1183": 1,
    "1405.4811": 2,
    "1406.2973": 1,
    "1407.1025": 2,
    "1407.4995": 2,
    "1409.3085": 2,
    "1409.5946": 3,
    "1410.8174": 1,
    "1411.0680": 1,
    "1411.2995": 2,
    "1411.5815": 1,
    "1412.0596": 1,
    "1412.5604": 3,
    "1501.04571": 2,
    "1502.06734": 2,
    "1503.01766": 4,
    "1503.02312": 2,
    "1503.04340": 3,
    "1505.00279": 1,
    "1505.04441": 3,
    "1507.08837": 2,
    "1508.03522": 2,
    "1509.00246": 3,
    "1509.05386": 3,
    "1510.07455": 2,
    "1511.00794": 2,
    "1511.04369": 2,
    "1511.08426": 2,
    "1512.06319": 2,
    "1606.00608": 4,
    "1607.03656": 2,
    "1607.05277": 2,
    "1607.08115": 1,
    "1607.08121": 2,
    "1609.00124": 2,
    "1610.07972": 1,
    "1611.00705": 2,
    "1611.01458": 1,
    "1611.04791": 1,
    "1702.05492": 3,
    "1702.08838": 1,
    "1705.06542": 1,
    "1705.11047": 4,
    "1706.07329": 2,
    "1707.06434": 2,
    "1707.09625": 2,
    "1708.00362": 2,
    "1710.08243": 1,
    "1710.11013": 2,
    "1710.11101": 4,
    "1712.07546": 2,
    "1802.09417": 2,
    "1803.01950": 1,
    "1804.02082": 1,
    "1804.04964": 1,
    "1805.05190": 2,
    "1805.05347": 2,
    "1805.07168": 1,
    "1807.03481": 2,
    "1810.02428": 2,
    "1810.12838": 2,
    "1811.02817": 1,
    "1811.04899": 1,
    "1812.06069": 1,
    "1903.10048": 2,
    "1904.03507": 4,
    "1905.00652": 2,
    "1908.03136": 2,
    "1909.12657": 3,
    "1910.03584": 3,
    "1910.06341": 2,
    "1910.09249": 1,
    "1911.00003": 1,
    "1911.08389": 1,
    "1912.08854": 3,
    "2001.00024": 1,
    "2004.00096": 3,
    "2004.07248": 2,
    "2004.07254": 2,
    "2005.05343": 3,
    "2005.05566": 2,
    "2005.11073": 1,
    "2005.12688": 1,
    "2006.10038": 2,
    "2006.16229": 5,
    "2006.16248": 2,
    "2007.00668": 2,
    "2007.04225": 3,
    "2007.11630": 1,
    "2008.00773": 1,
    "2008.00882": 2,
    "2009.07848": 1,
    "2009.09539": 1,
    "2010.00009": 1,
    "2010.15337": 3,
    "2011.12127": 2,
    "2012.02591": 1,
    "2101.05139": 2,
    "2102.11305": 2,
    "2102.13633": 2,
    "2103.02492": 3,
    "2104.00025": 2,
    "2104.06423": 1,
    "2104.07040": 1,
    "2104.08170": 1,
    "2105.00509": 2,
    "2106.09032": 1,
    "2106.14897": 3,
    "2107.01166": 2,
    "2107.01628": 3,
    "2108.02203": 2,
    "2108.10324": 2,
    "2110.00968": 2,
    "2110.03521": 1,
    "2110.06942": 2,
    "2110.08041": 1,
    "2111.00474": 1,
    "2111.02427": 2,
    "2111.07103": 1,
    "2112.02090": 1,
    "2112.11875": 1,
    "2202.03451": 3,
    "2203.01338": 3,
    "2203.16012": 2,
    "2204.13709": 1,
    "2206.06472": 5,
    "2206.08909": 2,
    "2206.12538": 2,
    "2206.14736": 3,
    "2207.07760": 3,
    "2207.08339": 3,
    "2209.06031": 7,
    "2209.07355": 2,
    "2210.02469": 1,
    "2210.15607": 2,
    "2211.01380": 2,
    "2212.04924": 2,
    "2212.11328": 1,
    "2212.14039": 4,
    "2301.09805": 5,
    "2302.00689": 2,
    "2304.02322": 2,
    "2304.02527": 2,
    "2304.04792": 2,
    "2304.05916": 1,
    "2305.07012": 3,
    "2305.07649": 2,
    "2307.01993": 1,
    "2308.00738": 2,
    "2308.04015": 1,
    "2309.01016": 2,
    "2311.03907": 1,
    "2311.06773": 1,
    "2311.15926": 1,
    "2311.16235": 2,
    "2401.15184": 4,
    "2403.14656": 1,
    "2404.07825": 2,
    "2404.16454": 2,
    "2404.16925": 4,
    "2404.18447": 2,
    "2405.00898": 1,
    "2405.18504": 3,
    "2406.18721": 1,
    "2406.19386": 3,
    "2406.20009": 4,
    "2407.19181": 2,
    "2408.04592": 2,
    "2409.04395": 2,
    "2409.15943": 2,
    "2410.02328": 2,
    "2410.18947": 2,
    "2411.02157": 2,
    "2501.13930": 1,
    "2502.15892": 2,
    "2502.20257": 2,
    "2503.03397": 1,
    "2503.09452": 2,
    "2503.11480": 2,
    "2503.21925": 2,
    "2505.02553": 3,
    "2505.18143": 1,
    "2506.00755": 4,
    "2506.04400": 1,
    "2506.10945": 1,
    "2506.16559": 1,
    "2507.00689": 3,
    "2509.02850": 3,
    "2509.03708": 2,
    "2509.04688": 2,
    "2510.05823": 1,
    "2510.12800": 3,
    "2510.22788": 1,
    "2512.07026": 3,
    "2512.11796": 2,
    "2512.16777": 2,
    "2512.21282": 1,
    "2601.06010": 1,
    "2601.14206": 1,
    "2601.15377": 4,
    "2601.15842": 1,
    "2601.16262": 1,
    "2601.18576": 2,
    "2602.00436": 2,
    "2602.22121": 1,
    "2602.22336": 2,
    "2602.22515": 1,
    "2602.23213": 3,
    "2603.03062": 1,
    "2603.15820": 2,
    "2603.20792": 5,
    "2603.29091": 3,
    "2604.00095": 2,
    "2604.15820": 1,
    "2605.15150": 1,
    "2605.22424": 2,
    "2606.03836": 5,
    "2606.05719": 1,
    "2607.06050": 2,
    "2607.14861": 1,
    "2607.15813": 1,
    "2608.16588": 1,
    "2609.12588": 2,
    "2609.13106": 2,
    "2609.28634": 2,
    "2609.31189": 3,
    "2610.15199": 2,
    "2610.35286": 1,
    "2611.11534": 1,
    "2611.11670": 2,
    "2611.14188": 3,
    "2611.17936": 1,
    "2611.19470": 1,
    "2611.26720": 1,
    "2611.34829": 1,
    "2611.38488": 1,
    "2611.39042": 1,
    "2611.41799": 1,
    "2612.00849": 1,
    "2612.02372": 1,
    "2612.04479": 1,
    "2612.07961": 1,
    "2612.15680": 1,
    "2612.16307": 1,
    "2612.20536": 1,
    "2612.41414": 1,
    "gr-qc/9411007": 1,
    "quant-ph/0505092": 3,
    "quant-ph/0509167": 3,
    "math-ph/9909007": 2,
    "hep-lat/0012014": 1,
    "hep-lat/9307016": 1,
    "hep-lat/9609003": 1,
    "hep-th/9508015": 1,
    "cond-mat/0508554": 3,
    "hep-lat/0701004": 2,
    "hep-lat/0310062": 2,
    "hep-lat/9912038": 1,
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
