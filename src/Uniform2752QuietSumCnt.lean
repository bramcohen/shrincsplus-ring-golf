import Mathlib.Algebra.BigOperators.Ring.Finset
import Uniform2752QuietMatchLt

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twentieth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"sum `D_t` over the ring": the totals of the band vectors).
Statement first. `sum_cnt`: `∑ r ∈ range 2049, cnt b L r = L`. `vtotal_cnt`: `vtotal (cnt b L) = L`.
`vtotal_vsmul`: `vtotal (vsmul k p) = k * vtotal p`. `vtotal_two_bands`: `vtotal (vadd (cnt b0 L0) (cnt b1 L1)) = L0 + L1`.
The hypotheses are jointly satisfiable (any `b`, `L`, `k`, `p`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem band_eq_filter (b L r : ℕ) :
    band b L r = (Finset.Ico b (b + L)).filter (fun x => x % 2049 = r) := by
  ext x
  rw [mem_band, Finset.mem_filter, Finset.mem_Ico]

theorem sum_cnt (b L : ℕ) : ∑ r ∈ range 2049, cnt b L r = L := by
  have h : (Finset.Ico b (b + L)).card =
      ∑ r ∈ range 2049, ((Finset.Ico b (b + L)).filter (fun x => x % 2049 = r)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun x => x % 2049)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h
  refine Eq.trans (Finset.sum_congr rfl (fun r _ => ?_)) h.symm
  unfold cnt
  rw [band_eq_filter]

theorem vtotal_cnt (b L : ℕ) : vtotal (cnt b L) = L := sum_cnt b L

theorem vtotal_vsmul (k : ℕ) (p : ℕ → ℕ) : vtotal (vsmul k p) = k * vtotal p := by
  unfold vtotal vsmul
  rw [Finset.mul_sum]

theorem vtotal_two_bands (b0 L0 b1 L1 : ℕ) :
    vtotal (vadd (cnt b0 L0) (cnt b1 L1)) = L0 + L1 := by
  rw [vtotal_vadd, vtotal_cnt, vtotal_cnt]

#print axioms sum_cnt
#print axioms vtotal_vsmul
#print axioms vtotal_two_bands
end Short2755.Primary.RootGame.Alias29.Reentry
