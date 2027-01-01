"""Reprice two imports against the frozen graph after the leaf interface."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name("LeafValues2752.py")))
g, reach, cost, role = (model[k] for k in ("g", "reach", "cost", "role"))
before = reach()
for client, old, new in [
    ("SignGiveUpCover2752", "Uniform2752FreshFromQuotes",
     "PaidRetry2752 Uniform2752FreshVisitAvg2 Uniform2752PaidBridge"),
    ("Top2752ScanPackets", "HT3RouteMarksTip",
     "Alias29TreeDouble HT3Coeff2752 HT3LaunchMatched2752 HT3LaunchRetry2752 HT3RootScan2752 SignPathPads"),
]:
    initial = reach()
    g[client].remove(old)
    g[client].update(new.split())
    remaining = reach()
    assert remaining < initial
    dropped = initial - remaining
    print(client, len(dropped), sum(cost[n] for n in dropped))
    for r in sorted({role[n] for n in dropped}):
        print(r, sum(cost[n] for n in dropped if role[n] == r))
    extra = sum(len("import " + n + "\n") for n in new.split()) - len("import " + old + "\n")
    print(role[client], "extra", extra)
drop = before - reach()
assert len(drop) == 22 and "Top2752ScanPairWide" not in drop
print(sha256(("\n".join(sorted(drop)) + "\n").encode()).hexdigest())
