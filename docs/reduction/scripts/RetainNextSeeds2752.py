"""First-column certificates for the three loads after six."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactNext2752 import walk


def emit(q, u):
    assert q in (7, 8, 9) and u in (16, 32, 64)
    block, ordinary, fresh, columns, states = next(walk(q, u))
    assert block == 1 and not ordinary
    assert len(states) == {7: 419, 8: 618, 9: 870}[q]
    assert len(columns) == len(fresh) == {7: 294, 8: 450, 9: 660}[q]
    rows = []
    for (k, x, rem, n, tx, tag, inc, seen, e), d in sorted(columns.items()):
        assert not inc and not seen and max(k, x, rem, n) < 32 and max(tx, tag) < 4
        rows.append(f"  ((⟨{k},{x},{rem},{n},{tx},{tag},false,false⟩,{e}),{d})")
    body = ",\n".join(rows)
    return f"""import RetainNextInput{q}_{u}2752
import RetainBands2752

namespace RetainPacked2752.Width{u}Q{q}
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def seed : Batch Column := [
{body}]

def reduced := seed.foldr RetainBatch2752.attach []

theorem seed_eq :
    radix (fun x => rowIndex x.1) 26
      (expand (freshColumns {q}) (youngList {u} 1 {q} (mass config{q} 0))) = seed := by
  decide +kernel

theorem firstRows_eq : firstRows config{q} = reduced := by
  unfold reduced
  rw [← seed_eq]
  rfl

end RetainPacked2752.Width{u}Q{q}
"""
