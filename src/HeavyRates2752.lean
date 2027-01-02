import HeavySelection2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x}
variable {b y : Bucket n}

def joinCap (j r : ℕ) : ℚ := if r ≤ oldEnd j then 1/2048 else 4/2048
def extraCap (j r : ℕ) : ℚ := if r ≤ oldEnd j then 1/2048 else 16/2048

theorem guard_cap (lo : 36 ≤ j) (hi : j < 44) (r : ℕ) :
    guardUnits r / 2048 ≤ extraCap j r := by
  unfold extraCap
  split
  · next h => rw [guard_old (old_lag lo hi rfl h).2.2]
  · exact div_le_div_of_nonneg_right (guard_bound r) (by norm_num)

theorem base_cap (lo : 36 ≤ j) (hi : j < 44) (i : Fin n) (nc : i ∉ v.C) :
    ratePer v i ≤ extraCap j (begins v i) := by
  have bnd : v.base i / 2048 ≤ extraCap j (begins v i) := by
    unfold Population.base datedRate extraCap
    rw [if_neg nc]
    by_cases u : i ∈ v.U
    · rw [if_pos u]
      split <;> norm_num
    have r := (mem_union.mp ((mem_union.mp (v.all i)).resolve_right nc)).resolve_right u
    rw [if_neg u,begins,if_pos r]
    split
    · next h =>
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast dated_old (v.d i) lo hi h
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (dated_bound j (v.r i) (v.d i)).trans (by decide : 8 ≤ 16)
  unfold ratePer
  rcases le_total (v.base i) (guardUnits (begins v i)) with h|h
  · rw [max_eq_right h]
    exact guard_cap lo hi _
  · rwa [max_eq_left h]

theorem join_cap (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (lo : 36 ≤ j) (hi : j < 44) (s : ℕ) (hs : s = if j < 40 then 40 else 44)
    (i : Fin n) (nc : i ∉ v.C)
    (ready : i ∈ v.R → v.d i = 0 ∨ 2049 < (1+(v.d i).natAbs)*2^(s-v.r i)) :
    1/(2:ℚ)^min 11 (s-begins v i) ≤ joinCap j (begins v i) := by
  unfold joinCap
  split
  · next old =>
      rw [min_eq_left (old_lag lo hi hs old).2.1]
      norm_num
  · have age : 9 ≤ s-begins v i := by
      unfold begins
      split
      · next r => exact ready_age gen hit i r s (ready r)
      · next nr =>
          have u := (mem_union.mp ((mem_union.mp (v.all i)).resolve_right nc)).resolve_left nr
          rw [if_pos u]
          split at hs <;> omega
    have h : (2:ℚ)^9 ≤ 2^min 11 (s-begins v i) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num)

#print axioms guard_cap
#print axioms base_cap
#print axioms join_cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
