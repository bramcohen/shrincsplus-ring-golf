"""Local source inventory and arithmetic for the offset retain statement."""
from functools import cache
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SRC = ROOT/"src"
sys.path[:0] = [str(HERE),str(ROOT/"tools")]
from build import header_imports, src_path, excluded_tables, EXTERNAL_ROOTS
from Uniform2754WorkerThreeWalkSum import read_prices

W = "Uniform2754ChainWarmProof"
J = "Uniform2754ChainRadiusProofJointShift"
H = W+"TraceLagHorner"
EXCLUDED = excluded_tables()


@cache
def edges(name):
    return header_imports(src_path(name).read_text())


def gaps(name):
    todo = [name]
    seen = set()
    holes = set()
    while todo:
        m = todo.pop()
        if m in seen or m.split('.')[0] in EXTERNAL_ROOTS:
            continue
        seen.add(m)
        if src_path(m).exists():
            todo.extend(edges(m))
        else:
            holes.add(m)
    return holes


def inventory():
    modules = [W+x for x in ('Q3','FourPrice','FiveTightPrice','SixPrice','SevenPackedPrice')]
    modules += [H+'MenuQ8Load']+[H+f'AnyQ{q}Load' for q in range(9,29)]
    amounts = []
    for q,name in enumerate(modules,3):
        if src_path(name).exists():
            text = src_path(name).read_text()
            amounts += [(q,int(x)) for x in re.findall(
                rf'theorem load\w+ : Tight.Witness \(2\^500\) {q-1} \((\d+)/10\^9\)',text)]
    direct = src_path("WarmDirect2752").read_text()
    caps = list(map(int, re.search(r"def ceilings .*? :=\s*\[([0-9,\s]+)\]", direct)[1].split(",")))
    assert len(caps) == 28 and sum(caps) == 958914184783
    assert "theorem direct_of_loads" in direct
    assert amounts == [(q, caps[q-1]) for q in (3, 4, 6, 7)]
    print("Warm declarations", amounts)
    print("Missing indexed endpoints", [q for q,m in enumerate(modules,3)
                                        if not src_path(m).exists()])
    joined = src_path(J+"LightJoined").read_text()
    for q in range(3, 20):
        assert f"entire grid settings{q} {q-1} flight{q}" in joined
    small = []
    for q, (module, lemma) in enumerate([("PriceThree","paidThree"),
                                         ("FourOnce","paidFourOnce"),
                                         ("FiveTotal","paidFive")],3):
        body = src_path(J+"Light"+module).read_text()
        small.append(int(re.search(
            rf"theorem {lemma} : measured {q-1} ≤ (\d+)/10\^9",body)[1]))
    widths, _ = read_prices()
    walk = [sum(widths[q]) for q in range(3,29)]
    assert walk[:3] == [20,630,16156]
    assert sum(walk) == 103713903664
    mixed = sum(small) + sum(walk[3:])
    assert mixed == 105096406426
    installed = 1072498194000
    lifted = sum(caps) + 154315223000
    for d in (installed, lifted):
        for t in (sum(walk), mixed):
            assert d+t <= 1394359705924 < 1432000000000
            print("D, T, F, packed room (before fee)",d,t,d+t,1394359705924-d-t)

    targets = [m for m in modules if src_path(m).exists()]
    targets += [J+x for x in ('Joined','LightJoined','LightPriceThree','LightFourOnce','LightFiveTotal')]
    targets += ['Uniform2752ChainWarmFour','Uniform2752LightComputedFlights',
                'Uniform2754LightFlight','Uniform2754LightLargeTickets',
                'Uniform2754LightStreamFlight','Uniform2754ChainRimWarmMasks',
                'Uniform2754ChainRimWarmSweep']
    targets.append("WarmDirect2752")
    targets.extend(["Uniform2754ChainRimOffsetLibrary", J+"Deck",
                    "Uniform2752LocalFourRetained", J+"LightTop", J+"LightTotal"])
    main = ["Uniform2754ChainRim"+x for x in ("OffsetLibrary","WarmMasks","WarmSweep")]
    main += [J+x for x in ("Deck","Joined","LightJoined","LightTop","LightTotal")]
    missing = set().union(*(gaps(name) for name in main))
    print("Main route distinct excluded, unlisted",len(missing & EXCLUDED),len(missing-EXCLUDED))
    assert not missing-EXCLUDED
    for name in targets:
        holes = gaps(name)
        print(name,len(holes & EXCLUDED),len(holes-EXCLUDED),
              sorted(holes & EXCLUDED)[:1],sorted(holes-EXCLUDED)[:1])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    inventory()
