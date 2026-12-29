"""Replay the 408 joint terminal rows and emit their nine-label sums in Lean."""
from hashlib import sha256
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path.cwd() / "docs/reduction/scripts"))
import deep_final as final


def quotes():
    keys = [(k, q, j) for q in range(29, 46) for k in range(3) for j in range(36, 44)]
    weights = final.large.early.weights()
    ws = {(True, k, q): weights[16 << k, q] for k, q, _ in keys}
    specs = [final.guard.spec_for(key, ws) for key in keys]
    prices = [final.make(40), final.make(44)]
    result = {}
    digest = sha256()
    with tempfile.TemporaryDirectory() as work:
        program = Path(work) / "prefix"
        final.large.fold.compile_program(program)
        raw_rows = final.large.fold.generate(program, specs, centers=True)
        for key, spec, raw in zip(keys, specs, raw_rows, strict=True):
            k, q, j = key
            data, loss = final.guard.decode(spec, raw)
            cells = final.row(prices[j >= 40], q, j, ws[True, k, q], data, loss)
            digest.update((" ".join(map(str, (*key, *cells))) + "\n").encode())
            result[key] = sum(cells)
    if digest.hexdigest() != "f7eae39c6c3c10473ff8d3d6f143600ae3a8ea93353756c679bf6b27c37b9a06":
        raise ValueError("deep_final transcript mismatch")
    return result


def render(table):
    lines = [
        "import Uniform2752LargePortTotals",
        "",
        "/-!",
        "# Last eight date prices by width and load",
        "",
        "Regenerate from the repository root with",
        "`python3 -IB generators/large_date_caps.py`.",
        "Each date has three lists in width order, with loads 29 through 45.",
        "Each cell sums the nine integer ceilings from deep_final.py.",
        "Only the sums are used to compare with physical histories.",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort",
        "open Finset",
        "open scoped Classical",
        "noncomputable section",
        "",
        "private def dates : List (List ℕ) := [",
    ]
    for j in range(36, 44):
        for k in range(3):
            row = [table[k, q, j] for q in range(29, 46)]
            lines.append(f"  {row},")
    lines[-1] = lines[-1][:-1] + "]"
    return "\n".join(lines) + """

def dateCap (k : Fin 3) (q j : ℕ) : ℕ :=
  if q < 29 ∨ j < 36 then 0 else
    ((dates.getD ((j-36)*3+k.val) []).getD (q-29) 0)

private def allLoads (j : ℕ) : ℕ :=
  ∑ k : Fin 3, ∑ i ∈ Ico 28 45, dateCap k (i+1) j

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
private theorem perDate : ∀ i : Fin 8, allLoads (i.val+36) = dateTicks (i.val+36) := by
  decide +kernel

theorem dateBounds (p : Prices)
    (h : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, last p k (i+1) j ≤ dateCap k (i+1) j) :
    ∀ j ∈ Ico 36 44, below (fun k q => last p k q j) ≤ dateTicks j := by
  intro j hj
  have e : allLoads j = dateTicks j := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hj
    simpa only [Nat.sub_add_cancel lo] using perDate ⟨j-36, by omega⟩
  rw [← e]
  rw [below_eq]
  unfold allLoads
  rw [Nat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  have := mem_Ico.mp hi
  have cut : ∀ t : Fin 3, 46 ≤ edgeCut t := by decide +kernel
  have hk := cut k
  exact h k i (mem_range.mpr (by omega)) ⟨by omega, by omega⟩ (by omega) j hj

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
"""


if __name__ == "__main__":
    dest = Path(__file__).resolve().parents[1] / "src/Uniform2752LargeDateCaps.lean"
    dest.write_text(render(quotes()))
