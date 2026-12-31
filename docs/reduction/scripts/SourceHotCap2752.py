"""Upper widths after capping the hot count of the final book."""
from pathlib import Path
import argparse
import os
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import SourceRankEnvelope2752 as env


def generate(combined):
    if combined:
        src = env.generate()
        src = src.replace("alpha=atoi(argv[2]);","alpha=atoi(argv[2]); cut=atoi(argv[3]);")
    else:
        src = (HERE / "Uniform2754WorkerThreeWalkBill2752.cpp").read_text()
        src = src.replace('int main() {','int main(int argc,char **argv) {\n  cut=atoi(argv[1]);')
    src = src.replace('namespace bill {','int cut;\nnamespace bill {')
    assert src.count('for (int t = 0; t <= p; ++t)') == 2
    src = src.replace('for (int t = 0; t <= p; ++t)', 'for (int t = 0; t <= min(cut,p); ++t)')
    assert src.count('fee[u + t][late]') == 1
    return src.replace('fee[u + t][late]','fee[u + t][min(cut,late)]')


def audit(q, caps, rank, f):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "hot.cpp"
        exe = path.with_suffix("")
        path.write_text(generate(bool(rank)))
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run(compiler + ["-O3", "-std=c++20", "-I", HERE, path, "-o", exe],
                       check=True)
        for cap in caps:
            f.seek(0)
            run = subprocess.run([exe,*map(str,rank),str(cap)],stdin=f,
                                 stdout=subprocess.PIPE,check=True)
            env.report(q,cap,rank,run.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=range(6,29))
    parser.add_argument("caps", type=int, nargs="+")
    parser.add_argument("--rank", type=int, nargs=2, default=[])
    parser.add_argument("--input", type=Path)
    args = parser.parse_args()
    assert __debug__ and all(0 <= c <= args.q for c in args.caps)
    if args.rank:
        h,a = args.rank
        assert 1 <= h <= args.q and 0 <= a <= 16
    if args.input:
        with args.input.open() as f:
            assert int(f.readline().split()[0]) == args.q
            audit(args.q,args.caps,args.rank,f)
    else:
        with tempfile.TemporaryFile("w+",encoding="ascii") as f:
            env.bill.source.output(args.q,f)
            audit(args.q,args.caps,args.rank,f)
