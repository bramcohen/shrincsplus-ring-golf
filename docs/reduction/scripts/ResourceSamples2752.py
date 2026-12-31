"""Static inventories and source-matched queue observations for the resource ledger."""
from collections import defaultdict
from decimal import Decimal
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re
import sys

MAIN = "9b5586cc323edc13f7acf9ece4db75b94dcc9767"
PRODUCT = "6263f64d0bab010f015a326d050f72f4b62a9686"
SIGN = "0c6a473ce3b02cea4d3803e047780a8ca4fbb143"
GROUPS = [
    ("1.1.1", PRODUCT, r"Uniform2752FinalPProductCell6_16(?!Guard|GBank)"),
    ("1.2.1", PRODUCT, r"Uniform2752FinalPProductCell6_16(Guard|GBank)"),
    ("1.2.5", PRODUCT, "Uniform2752FinalPProductCell10_16StepG"),
    ("1.2.24", PRODUCT, "Uniform2752FinalPProductCell10_32StepG"),
    ("1.3.4", PRODUCT, "Uniform2752FinalPProductGBankQ10"),
    ("1.5", PRODUCT, "Uniform2752FinalPProductRank"),
    ("3.1", "e7a71f21ac6fc301420e3bf771ce35645f1c60d5", "Reader(Physical|Menu|Owner)|SignMenu"),
    ("3.2", "db06cde4dffdeea0df88d6bda8f58e1aefd1a6d9", "Reader(Measure|Installed)"),
    ("3.3", SIGN, "Uniform2752Nonce|Nonce|Reader(Release|VerifierRelease)"),
    ("3.4", "c3cdfcf8ec826009a526e1e7cbcbb7ba11e20ad9", "SignLogRingRead"),
    ("3.4", "608184ede962c9e172fe201fad8feb3aec8ce7c7", "R9aPayment"),
    ("4.1", MAIN, "Retain|Uniform2752Retain"),
    ("4.2", MAIN, "Uniform2752WalkGuard"),
    ("4.2", "16e20263b66ee82e459e610b0eb725df6083e9d2", "Source"),
    ("5.1", MAIN, "Uniform2752InteriorBandSieve"),
    ("5.2", MAIN, "Uniform2752Interior(?!BandSieve)"),
    ("5.3", "5efba78c46dc99bd6c11ecb556441fc361e9cede", "Uniform2752Interior(Param|History)"),
    ("6.1", MAIN, "LateDirect"),
    ("6.2", MAIN, "Uniform2754(ChainLateProof|LateProduct)"),
    ("6.3", MAIN, "Uniform2752LatePort|LowBalance2752|Uniform2752LocalFourHM1"),
    ("7.1", SIGN, "SignLog(A5|HT3|Heap|Lower|Upper)"),
    ("7.2", SIGN, "SignLog(Cap|Owner)"),
]
JOBS = ["P-20261229T232229-primary-capsplit2", "P-20261230T032701-primary-capsplit3",
        "P-20261230T150400-primary-a5lower2"]


@lru_cache(None)
def tree(rev):
    files = {}
    from hashlib import sha1
    folder = Path(sys.argv[2]) / rev[:9] / 'src'
    if not folder.is_dir():
        raise FileNotFoundError(folder)
    for p in sorted(folder.glob('*.lean')):
        data = p.read_bytes()
        blob = sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()
        files[p.stem] = (blob, len(data))
    return files


def main(root):
    groups = defaultdict(dict)
    names = set()
    for code, rev, pattern in GROUPS:
        for name, entry in tree(rev).items():
            if re.match(pattern, name):
                assert name not in names, name
                names.add(name)
                groups[code][name] = (rev, entry[1])
    logs = defaultdict(list)
    for job in JOBS:
        for log in (root / job).glob("*.log"):
            if log.stem in names:
                logs[log.stem].append(log)
    print("group files bytes largest timed seconds rss_count max_RSS_bytes")
    for code, files in groups.items():
        times, peaks = {}, {}
        for name, (rev, size) in files.items():
            if not logs[name]:
                continue
            digest = sha256((Path(sys.argv[2])/rev[:9]/'src'/(name+'.lean')).read_bytes()).digest()
            for log in logs[name]:
                src = log.with_suffix(".lean")
                if not src.exists() or sha256(src.read_bytes()).digest() != digest:
                    continue
                data = log.read_text(errors="replace")
                rss = re.findall(r"(\d+)\s+maximum resident set size", data)
                if rss:
                    peaks[name] = max(peaks.get(name, 0), *map(int, rss))
                secs = re.findall(r"([0-9.]+) real\s+", data)
                if len(secs) == 1 and log.with_suffix(".olean").exists() and "error:" not in data:
                    times[name] = min(times.get(name, Decimal("Infinity")), Decimal(secs[0]))
        sizes = [size for _, size in files.values()]
        print(code, len(files), sum(sizes), max(sizes), len(times), sum(times.values()),
              len(peaks), max(peaks.values(), default=0))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
