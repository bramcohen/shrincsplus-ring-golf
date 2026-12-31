"""Produce an isolated, dependency-ordered D1 source tree for Lean checking."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
from build import header_imports, uniform_globs

PREFIX = 'Uniform2754IncompleteD1'
BUNDLE = 'Uniform2754D1Bundle'

# Load the canonical equation lemmas before the first bundle that rewrites
# the corresponding definitions. Otherwise Lean can generate duplicate
# declarations when independent branches meet in a later import.
PREFIX_IMPORTS = {
    'Ranks': ('Count',),
    'Draws': ('Old', 'Reset'),
    'Moves': ('Accrue', 'Flags'),
    'Replay': ('RationalForward',),
    'Turn': ('Extra',),
}

# Each line takes the as-yet unassigned dependencies of the listed roots.
# Keep numerical checks apart from the physical proof and its larger imports.
LIGHT = """
Moments FullAudit SingleAudit SingleProfile
Ranks RankCache RankTable
RankCells RankRunTotal
Checks RankKeySum
Quotes RankPriceData0 RankPriceData1 RankPriceData2
Draws FastDraw ThinOld ThinClip ScaleMask SlotReset ScatterTest
Moves MiddleSeed MiddleScalar ClassUnit ClassShift
Routes PackedCore
Seeds SeedPair SeedThin SeedSplit PackedSlice
Prices RankAmount ProbeCore
Pack MiddlePack EighthRates
Rates FourthNumbers FifthNumbers
SevenCore SevenRows
"""
HEAVY = """
Top Amplitude DrawPair
Replay ExactLayer
Thinning ThinStrictDot
Roots ShortAnchor QuietAnchor FourthAnchor FifthAnchor
Fold MiddleFold EighthTail
More ProbeCoreEq BlockDot SurvivorMove TerminalSum
Dates SliceSixthAnchor SliceSeventhAnchor
Bank SliceSixthBank SliceSeventhBank
Ledger Cells Catalog
Exact Exact
Outer Outer ShortMarker ShortChord Count
Budget CellBudget
Invoice Invoice
Travel EmptyCases
Cells CellCheck
Turn TurnCover IdleMove PhysicalMoves
Trace Rebate
Move MoveCover LeafBound
Funding FundedBound
Assembly PhysicalAssembly RealizedMove
Physical Physical
Profile MomentFields AnchoredCell
Area AreaFields MarkerCap
Sweep SweepLine SweepLocate SweepRoom
Bound SingleBounds QuietBounds FourthBounds FifthBounds SliceSixthBounds SliceSeventhBounds
Channels CloseBatch SplitBatch SplitLayer PackedAnchor SeedPlan
"""


def collect(stage):
    lake = (ROOT / 'lakefile.toml').read_text()
    names = re.findall(r'^  "(Uniform2754IncompleteD1\w+)",?$', uniform_globs(lake).group(), re.M)
    # The 2,752 line (D1.At2752) is built separately and is not part of this bundle.
    names = [n for n in names if not n.endswith('2752')]
    paths = {n: ROOT / 'src' / (n+'.lean') for n in names}
    # Check the standalone copies, then insert regenerated copies in manifest
    # order so that bundle ownership and source digests remain reproducible.
    manifest = (ROOT / 'docs' / 'd1_generated.sha256').read_text().splitlines()
    generated = {Path(name).stem: digest for digest, name in map(str.split, manifest)}
    for name in sorted(paths.keys() & generated.keys()):
        path = paths.pop(name)
        if sha256(path.read_bytes()).hexdigest() != generated[name]:
            raise ValueError(f'Stale committed input {path.name}')
    commands = {
        'generated': ['sh', TOOLS / 'd1_generate_all.sh', stage],
        'slices': [sys.executable, '-I', '-B', TOOLS / 'd1_slices.py', stage, 'all'],
        'seven': [sys.executable, '-I', '-B', TOOLS / 'd1_seven.py', stage, 'all'],
    }
    for tag, cmd in commands.items():
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL,
                       env={**os.environ, 'D1_PYTHON': sys.executable})
        for line in (ROOT / 'docs' / f'd1_{tag}.sha256').read_text().splitlines():
            digest, name = line.split()
            p = stage / name
            if sha256(p.read_bytes()).hexdigest() != digest or p.stem in paths:
                raise ValueError(f'Stale or duplicate input {name}')
            paths[p.stem] = p
    return {name: p.read_text() for name, p in paths.items()}


def plan(deps):
    owner, groups = {}, {}

    def group(tag, roots):
        module = BUNDLE + tag
        batch = []

        def take(n):
            if n not in deps or n in owner:
                return
            owner[n] = module
            for x in deps[n]:
                take(x)
            batch.append(n)

        for root in roots:
            if root not in deps:
                raise ValueError(f'Missing root {root}')
            take(root)
        if batch:
            groups[module] = batch

    def take_roots(text):
        for line in text.strip().splitlines():
            tag, *roots = line.split()
            group(tag, [x if x in deps else PREFIX+x for x in roots])

    take_roots(LIGHT)
    for label, pat in [('Single', r'Single\d'), ('Fourth', r'Fourth(?:Data)?\d'),
                       ('Fifth', r'FifthData\d')]:
        group(label, [n for n in sorted(deps) if re.match(PREFIX+pat, n)])
    for u in (16, 32, 64):
        for prefix in (f'Slice{u}_', f'SliceSeven{u}'):
            group(prefix.rstrip('_'), [n for n in sorted(deps) if n.startswith(prefix)])
    take_roots(HEAVY)
    group('Rest', sorted(deps))
    return groups, owner


def generate(out, sources):
    deps = {n: header_imports(text) for n, text in sources.items()}
    groups, owner = plan(deps)
    dest = out / 'src'
    dest.mkdir(parents=True, exist_ok=True)
    closure = {}
    for name, members in groups.items():
        needed = {'Uniform2754LatePrefix' + x
                  for x in PREFIX_IMPORTS.get(name[len(BUNDLE):], ())}
        parts = []
        for n in members:
            text = sources[n]
            imports = re.findall(r'^import (\S+) *$', text, re.M)
            if imports != deps[n]:
                raise ValueError(f'Nonstandard import in {n}')
            for x in imports:
                if x.startswith((PREFIX, 'Slice')) and x not in sources:
                    raise ValueError(f'Missing D1 dependency {x} of {n}')
                needed.add(owner.get(x, x))
            body = re.sub(r'^import \S+ *\n', '', text, flags=re.M).strip()
            parts.append(f'-- {n}\nsection\n{body}\nend')
        needed.discard(name)
        inherited = set().union(*(closure.get(x, set()) for x in needed))
        closure[name] = needed | inherited
        header = '\n'.join('import '+x for x in sorted(needed-inherited))
        (dest / (name+'.lean')).write_text(header+'\n\n'+'\n\n'.join(parts)+'\n')
        print(name, flush=True)
    # This staging tree imports the rest of the project via LEAN_PATH.
    globs = 'globs = [\n' + ''.join(f'  "{n}",\n' for n in sorted(groups)) + ']\n'
    lake = (ROOT / 'lakefile.toml').read_text()
    block = uniform_globs(lake)
    (out / 'lakefile.toml').write_text(lake[:block.start()] + globs + lake[block.end():])
    (out / 'tools').mkdir(exist_ok=True)
    for tool in ('build.py', 'buildable.py'):
        shutil.copyfile(TOOLS / tool, out / 'tools' / tool)
    subprocess.run([sys.executable, '-I', '-B', out / 'tools' / 'buildable.py', '--check-globs'],
                   check=True, stdout=subprocess.DEVNULL)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    if args.out.resolve() == ROOT or (args.out / 'src').exists():
        parser.error('Choose a staging directory without an existing src tree')
    with TemporaryDirectory() as tmp:
        generate(args.out, collect(Path(tmp)))
