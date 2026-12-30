import SignLogHeapRootAllowance2752
import SignLogHeapTwinAllowance2752

/-!
The step budget of one lower search (`docs/reduction/SignLogAtRequestTraversal2752.md`, "A budget
at every lower search boundary" and "Fixed costs between cuts"; cost plan H9), as arithmetic on
counts.

* `Ledger`: counts of seek heads, scans, output bodies, and an initial root suffix (0 or 1),
  together with the loop steps (comparisons in seek suffixes, twin scans and indexed appends).
* `fixedCost L = 18·heads + 40·scans + 160·bodies + 40·suffix`.
* `fixed_le`: with `heads ≤ 4A`, `scans ≤ 2A`, `bodies ≤ A`, `suffix ≤ 1` (the counting argument of
  the note, `A` the reservations), the fixed part is at most `320A + 40` (`18·4 + 40·2 + 160 = 312`).
* `budget`: if, in addition, the loop steps are paid by the drops of the three allowances
  (`loops ≤ (Q₀ − Q) + (T₀ − T) + (D₀ − D)`), the search takes at most `320A + 40 + Q₀ + T₀ + D₀`.
* `terminal_fits`: an incomplete path of at most 12 frames at 320 each, one failed indexed
  insertion (2568) and the short control paths (1000) fit the terminal allowance 300000.
* `allowD_le`: the starting root allowance is at most `1280 (c₂ + c₃) + 256 · 81920`, since every
  summand `5 r (256 − r)` is at most `5 · 128²`.

The hypotheses of `fixed_le` and `budget` are plain inequalities on counts; any run with no
reservations, no heads and no scans satisfies them, so they are jointly satisfiable.
-/

namespace Alias29.U2752.LogHeap.Logical
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

/-- Counts of one search, between two cuts. -/
structure Ledger where
  heads : ℕ
  scans : ℕ
  bodies : ℕ
  suffix : ℕ
  loops : ℕ

def fixedCost (L : Ledger) : ℕ := 18 * L.heads + 40 * L.scans + 160 * L.bodies + 40 * L.suffix

def Ledger.steps (L : Ledger) : ℕ := fixedCost L + L.loops

theorem partition : 18 * 4 + 40 * 2 + 160 ≤ 320 := by decide

theorem fixed_le (L : Ledger) (A : ℕ) (h1 : L.heads ≤ 4 * A) (h2 : L.scans ≤ 2 * A)
    (h3 : L.bodies ≤ A) (h4 : L.suffix ≤ 1) : fixedCost L ≤ 320 * A + 40 := by
  unfold fixedCost
  omega

theorem budget (L : Ledger) (A Q₀ Q T₀ T D₀ D : ℕ) (h1 : L.heads ≤ 4 * A) (h2 : L.scans ≤ 2 * A)
    (h3 : L.bodies ≤ A) (h4 : L.suffix ≤ 1) (hQ : Q ≤ Q₀) (hT : T ≤ T₀) (hD : D ≤ D₀)
    (paid : L.loops + Q + T + D ≤ Q₀ + T₀ + D₀) :
    L.steps ≤ 320 * A + 40 + Q₀ + T₀ + D₀ := by
  have := fixed_le L A h1 h2 h3 h4
  unfold Ledger.steps
  omega

theorem terminal_fits : 12 * 320 + 2568 + 1000 ≤ 300000 := by decide

theorem summand_le (r : ℕ) : 5 * r * (256 - r) ≤ 81920 := by
  rcases Nat.lt_or_ge r 256 with h|h
  · obtain ⟨q,hq⟩ : ∃ q, 256 = r + q := ⟨256 - r,by omega⟩
    rw [show 256 - r = q by omega]
    have : 4 * (r * q) ≤ (r + q) * (r + q) := by
      nlinarith [sq_nonneg ((r : ℤ) - q)]
    rw [← hq] at this
    nlinarith
  · rw [show 256 - r = 0 by omega]; simp

theorem childAllow_le (H : Heap) (j : ℕ) : childAllow H j ≤ 128 * 81920 := by
  unfold childAllow
  calc ∑ b ∈ Finset.range 128, 5 * bucketLen H j b * (256 - bucketLen H j b)
      ≤ ∑ _b ∈ Finset.range 128, 81920 := Finset.sum_le_sum fun b _ => summand_le _
    _ = 128 * 81920 := by simp

theorem allowD_le (l : Layer) (H : Heap) :
    allowD l H ≤ 1280 * (capacity l 2 + capacity l 3) + 256 * 81920 := by
  unfold allowD childFree
  have a := childAllow_le H 2
  have b := childAllow_le H 3
  omega

end Alias29.U2752.LogHeap.Logical
