import Uniform2754ChainActiveThreshold
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {J : Type} [Fintype J] [DecidableEq J]
theorem rankTotal {b : ℕ} (r : J → Run) (z : J → Fin (Paths.radix b)) :
    rank (b:=b) r z 0 + (∑ j ∈ range 12, rank (b:=b) r z (j+1)) =
      ∑ j ∈ range 12, bin (Paths.radix b) (Frame.outcome b r z) j := by
  by_cases h : retained r
  · simp [rank,h]
  simp only [rank,h,if_false,sum_const_zero,add_zero]
  have v := ChainBins.total b r z (bounded (b:=b) r z)
  unfold coeff at v
  rw [←sum_div] at v
  have u := (Paths.limits b).1
  have eq : (∑ j ∈ range 12, (bin (Paths.radix b) (Frame.outcome b r z) j:ℚ)) =
      Frame.outcome b r z * (2048:ℚ) := by
    field_simp at v
    linarith only [v]
  exact_mod_cast eq.symm

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

theorem columnTotal (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) :
    columns k sw sh d 0 + (∑ j ∈ range 12, columns k sw sh d (j+1)) =
      ∑ j ∈ range 12, raw k sw sh d j := by
  unfold columns raw
  simp_rw [sum_comm (s:=range 12) (t:=univ)]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [←mul_sum,←mul_sum,←mul_add,rankTotal (b:=b)]

theorem matrixTotal (u b : ℕ) (s : H → Kind) (P : Finset H)
    (sw sh : Bool) (d : Fin 4) (a c : ℕ) :
    matrix u b s P sw sh d a c 0 + (∑ j ∈ range 12, matrix u b s P sw sh d a c (j+1)) =
      ∑ j ∈ range 12, ∑ k : Pick u b s P,
        if counts k .one = a ∧ counts k .two = c then raw k sw sh d j else 0 := by
  unfold matrix
  simp_rw [sum_comm (s:=range 12) (t:=univ)]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases e : counts k .one=a ∧ counts k .two=c
  · simpa only [if_pos e] using columnTotal k sw sh d
  simp [e]

#print axioms matrixTotal
end
end Uniform2754.ChainActive
