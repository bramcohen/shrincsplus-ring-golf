import Uniform2752WalkGuardWsumTotal

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.2 of the note Uniform2754WorkerThreeWalkGuard: the row weights of the valid rows with
first coordinate `k` are charged against the live mass of the column `k`, so a weight `f k`
depending only on `k` passes through (`wsum_regroup`):
`∑_{rows} wsum · f k ≤ ∑_k gross (eligible W) q k · f k`. The inner step (`inner_le`) is the
exchange of the sum over the age counts `c` with the sums over `F` and `G`. -/
namespace WarmCore.Intake.Light
open Finset Token

theorem inner_le (W : Occupancy) (q k i g : Nat) :
    ∑ F ∈ range (min i 1 + 1), ∑ G ∈ range (min g 1 + 1), wsum W q k i g F G ≤
      accumulate (fun c => accumulate (fun F => accumulate (fun G =>
        accumulate (fun C => eligible W k i g c F G C) (min c 1 + 1)) (min g 1 + 1)) 2)
        (q - k - i - g + 1) := by
  simp only [acc_eq, wsum, eligible]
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

theorem wsum_regroup (W : Occupancy) (q : Nat) (f : Nat → Nat) :
    ∑ x ∈ rowsAt q, wsum W q x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 * f x.1 ≤
      accumulate (fun k => gross (eligible W) q k * f k) (q + 1) := by
  rw [← bridge_rows q (fun x => wsum W q x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 * f x.1)]
  simp only [acc_eq]
  apply Finset.sum_le_sum
  intro k _
  unfold gross
  rw [acc_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [acc_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro g _
  simp only [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (inner_le W q k i g)

#print axioms inner_le
#print axioms wsum_regroup
end WarmCore.Intake.Light
