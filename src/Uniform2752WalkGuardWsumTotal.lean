import Uniform2752WalkGuardBridge

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: summing the row weights `wsum` over all
valid rows `(k,i,g,F,G)` gives at most the live mass `∑_k gross (eligible W) q k` (`wsum_total`).
Rows with `F > i` are zeroed by `eligible`, so the valid rows `F ≤ min i 1` keep every weight, and
the sum over the age counts `c` moves inside the sums over `F` and `G`. -/
namespace WarmCore.Intake.Light
open Finset Token

theorem wsum_total (W : Occupancy) (q : Nat) :
    ∑ x ∈ rowsAt q, wsum W q x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ≤
      accumulate (fun k => gross (eligible W) q k) (q + 1) := by
  rw [← bridge_rows q (fun x => wsum W q x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)]
  simp only [acc_eq, gross, eligible, wsum]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro g hg
  have e : q - (k + i + g) = q - k - i - g := by omega
  rw [e]
  calc ∑ F ∈ range (min i 1 + 1), ∑ G ∈ range (min g 1 + 1),
        ∑ c ∈ range (q - k - i - g + 1), ∑ C ∈ range (min c 1 + 1), W k i g c F G C
      = ∑ F ∈ range (min i 1 + 1), ∑ c ∈ range (q - k - i - g + 1), ∑ G ∈ range (min g 1 + 1),
          ∑ C ∈ range (min c 1 + 1), W k i g c F G C :=
        Finset.sum_congr rfl (fun F _ => Finset.sum_comm)
    _ = ∑ c ∈ range (q - k - i - g + 1), ∑ F ∈ range (min i 1 + 1), ∑ G ∈ range (min g 1 + 1),
          ∑ C ∈ range (min c 1 + 1), W k i g c F G C := Finset.sum_comm
    _ ≤ ∑ c ∈ range (q - k - i - g + 1), ∑ F ∈ range 2, ∑ G ∈ range (min g 1 + 1),
          ∑ C ∈ range (min c 1 + 1), (if i < F then 0 else W k i g c F G C) := by
        apply Finset.sum_le_sum
        intro c _
        have hs : range (min i 1 + 1) ⊆ range 2 := fun x hx =>
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
        refine Nat.le_trans (Nat.le_of_eq ?_) (Finset.sum_le_sum_of_subset hs)
        apply Finset.sum_congr rfl
        intro F hF
        have hF' : ¬ i < F := by have := Finset.mem_range.mp hF; omega
        simp only [if_neg hF']

#print axioms wsum_total
end WarmCore.Intake.Light
