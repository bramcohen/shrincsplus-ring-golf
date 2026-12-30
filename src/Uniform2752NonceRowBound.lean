import Uniform2752NonceDiagonal

/-! Decoded full arrays meet the clipped and occupancy estimates. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

variable {n : ℕ} {u w : Fin n → ℝ}

def rowMap (x : Row n) : Fin n → Alphabet := fun i => project (x i)

theorem pairPrice (hu : Light u) (hw : Light w) (i j : Fin n) :
    (∑ x : Row n, if i ≠ j ∧ rowMap x i = rowMap x j then u i * w j else 0) ≤
      (Fintype.card (Row n) : ℝ) * (63/64 * fee) * (u i * w j) := by
  let E := fun x : Row n => i ≠ j ∧ rowMap x i = rowMap x j
  have le : ((univ.filter E).card : ℝ) ≤ Fintype.card (Row n) * (63/64 * fee) := by
    by_cases e : i = j
    · subst j
      simp only [E,ne_eq,not_true_eq_false,false_and,filter_false,card_empty,Nat.cast_zero]
      unfold fee
      positivity
    · exact noncePrice i j e E fun _ h => h.2
  have nn := mul_nonneg (hu.bounds i).1 (hw.bounds j).1
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right le nn

theorem meanLow (hu : Light u) (hw : Light w) : average (statistic u w) ≤ 63/64 * fee := by
  have pos : (0 : ℝ) < Fintype.card (Row n) := by positivity
  unfold average
  rw [div_le_iff₀ pos]
  have le (x : Row n) : statistic u w x ≤ offDiag u w (rowMap x) :=
    clippedLe u w (rowMap x) (fun i => (hu.bounds i).1) (fun i => (hw.bounds i).1)
  refine (sum_le_sum (s := univ) (fun x _ => le x)).trans ?_
  unfold offDiag
  rw [regroup]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pairPrice hu hw i j).trans ?_
  simp only [← mul_sum,hw.total,mul_one,hu.total]
  exact le_of_eq (mul_comm _ _)

theorem rowClip (hu : Light u) (hw : Light w) :
    ((univ.filter (fun z : Row n => fee < clipped u w (rowMap z))).card : ℝ) ≤
      (Fintype.card (Row n) : ℝ) / 2^4095 :=
  lightTail hu hw (meanLow hu hw)

def crowded (y : Alphabet) (x : Row n) :=
  2048 < (univ.filter (fun i => rowMap x i = y)).card

theorem rowOccupancy (size : n ≤ 2 * Fintype.card Alphabet) (y : Alphabet) :
    ((univ.filter (fun z : Row n => crowded y z)).card : ℝ) ≤
      (Fintype.card (Row n) : ℝ) / 2^2042 := by
  let hit := fun a : Word => project a = y
  have one : ((univ.filter hit).card : ℝ) ≤ Fintype.card Word * atom := by
    simpa [hit] using wordMass {y}
  have nonneg : 0 ≤ atom := by unfold atom; positivity
  have limit : (Fintype.card (Fin n) : ℝ) ≤ 2 * Fintype.card Alphabet := by
    rw [Fintype.card_fin]
    exact_mod_cast size
  have len : (Fintype.card (Fin n) : ℝ) * atom ≤ 2*(1+1/2^56) := by
    refine (mul_le_mul_of_nonneg_right limit nonneg).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left atomBounds.2 (by norm_num)
  exact occupancyTail (fun x : Row n => (univ.filter (fun i => hit (x i))).card)
    (bucketMoment (I := Fin n) hit atom one len)

theorem rowFail (hu : Light u) (hw : Light w) (x : Row n)
    (bad : fee < offDiag u w (rowMap x)) :
    (∃ y, crowded y x) ∨ fee < clipped u w (rowMap x) := by
  by_cases ex : ∃ y, crowded y x
  · exact .inl ex
  right
  rw [exactClip u w (rowMap x) (fun i => (hu.bounds i).2) (fun i => (hw.bounds i).2)
    (fun y => le_of_not_gt (fun h => ex ⟨y,h⟩))]
  exact bad

#print axioms pairPrice
#print axioms meanLow
#print axioms rowClip
#print axioms rowOccupancy
#print axioms rowFail
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
