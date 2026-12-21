"""Write the numerical modules for the 42 mixed and 12 scalar D1 keys.

Pass the output directory as the sole argument. Module names are printed
in dependency order. Each proposed integer is checked by the Lean kernel.
"""
from pathlib import Path
import argparse

from incomplete_mixed_batch import generate as mixed
from incomplete_side_batch import generate as scalar, bridge


# Length, minimum age, count cap, price numerator and proposed numerator
# over 2^152. The two sides each use a scale of 2^76.
MIXED = """\
1 0 3 9 5988026413396114501991362059298
1 0 28 7 44520666328073939745638996029375349
1 0 7 9 76920975761532259739007217712298
1 1 10 7 31671772438303047331850658810549
1 0 10 9 332034661429840051058270701581452
1 0 10 7 103996018691982355324441420003903
1 0 8 7 36447137184224275588414071146627
1 0 8 9 130085317763945450794317478681195
1 0 2 9 2552455863595684468953751455269
1 0 2 7 379008705085966147994053491266
1 0 6 9 44137011934701048421884425087706
1 0 16 7 1307026207890470972590267444123869
1 0 12 7 259901648091671833796208309848141
2 0 3 7 23878614766510268605142301575508
2 0 3 9 124572952830164418365434980947135
2 0 28 7 937453203337682027860721375378964695
2 0 7 9 1553758742386557934277520314699527
2 0 7 7 444136938620135501299120938991871
2 1 10 7 617979396808743648899051412846064
2 0 4 7 55931426480477873458411476686086
2 1 14 7 3545770092484435568515516898713116
2 0 10 9 6595630846589993734669714596353006
2 0 10 7 2249692394228182799926930843286699
2 0 8 7 798388858489643270836168841908518
2 0 8 9 2611685244168561659433780136374082
2 0 6 9 897394646412998766315697220491386
2 0 16 7 27519102394427442546266272335898537
2 0 12 7 5562040381187586378843599900170793
3 0 28 7 643510489835820761652873962215062570
3 0 7 9 2271619248078458835542478578310247
3 0 4 9 433909346371212171106477665967406
3 0 10 9 8248322565132318822494338276654431
3 0 10 7 2587919083755864866128680502919774
3 0 8 9 3564830514577919938423176586714477
3 0 16 7 24509540053671533685798565134381409
3 0 12 7 6007058827328318678594808896955298
4 0 28 7 66191341422334433729853723542759076507
4 0 22 7 9483541502111063266590444357014137678
4 0 10 9 226028932047240937532923239842143387
4 0 8 9 87819196529432352115763582427575107
4 0 16 7 1177937173917393600811028474868833064
4 0 12 7 221985788376468493756942892720755515
"""

# Use the original joint220 precisions. A lane at age one also supplies
# the age-zero price with its first interval included.
SCALAR = (
    (2, 5, 76, (3,)),
    (2, 9, 78, (7,)),
    (5, 5, 65, (22,)),
    (5, 7, 64, (12, 16)),
    (5, 8, 68, (10, 8, 28)),
    (6, 6, 69, (22,)),
    (6, 7, 62, (12, 28, 16)),
)


def write_book(out):
    out.mkdir(parents=True, exist_ok=True)
    modules = []

    def write(name, body):
        if name in modules:
            raise ValueError(f"duplicate module {name}")
        (out / (name + ".lean")).write_text(body.rstrip() + "\n", encoding="utf-8")
        modules.append(name)

    for row in MIXED.splitlines():
        length, age, cap, price, expected = map(int, row.split())
        key = f"D1Mixed{length}M{age}C{cap}P{price}"
        write(key, mixed(key, length, age, cap, price, expected))
    if len(modules) != 42 or sum(len(x[3]) for x in SCALAR) != 12:
        raise ValueError("unexpected D1 key count")
    for length, price, bits, caps in SCALAR:
        key = f"D1Plain{length}P{price}"
        params = (key, length, price, [(1, c) for c in caps], bits, bits+2,
                  29, 2048-length, 270000000)
        write(key, scalar(*params))
        write(key + "Link", "import Uniform2754IncompleteSideBatchTotal\n"
              "import Uniform2754IncompleteSideCertificate\n"
              f"import {key}\n" + bridge(*params))
    return modules


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    print(*write_book(parser.parse_args().output), sep="\n")
