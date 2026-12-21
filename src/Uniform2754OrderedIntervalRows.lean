import Uniform2754ChainRepairRoundSheets
/-!
UNTESTED (not built by the author).

Piece (54): an archive `Interval` check by ROWS: one small kernel term per row `k`.

Primary's pricing run: the full-length self-verification `verify F F 0 78` of one mask did not fit in 14 GB (the kernel
caches every `catalogue.fast m k h` it reaches inside one `decide +kernel` term), while the length-40 probes did.  A
smaller kernel term per theorem is the cure, so the check is cut along `k` instead of along `n = k + h`:

* `rowOK F X k len`: the Boolean check `F k h <= X k h` for `h < len`;
* `interval_of_rows`: `Interval F X 0 (77+1)` from `rowOK F X k (78 - k) = true` for every `k < 78`.

Each row is its own theorem `decide +kernel` (78 theorems per sheet, generated), and the six sheets give 468 small ones; the
consumers (`correct_of_archive`, `dateTwelveBound_table8_of_sheets`) are unchanged.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

def rowOK (F X : Sheet) (k len : Nat) : Bool := sweep (fun h => Nat.ble (F k h) (X k h)) len

theorem interval_of_rows {F X : Sheet} (p : ∀ k, k < 78 → rowOK F X k (78 - k) = true) :
    Interval F X 0 (77+1) := by
  intro k h _ hk
  have t := swept (p k (by omega)) h (by omega)
  exact Nat.le_of_ble_eq_true t

#print axioms interval_of_rows

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
