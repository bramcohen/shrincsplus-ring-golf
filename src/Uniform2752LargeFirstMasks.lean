import Uniform2752LargeFirstLaw
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Field

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Masks

/-- Remove one bit of ambiguity from the table of inclusive counts. -/
def unpack (raw : Miss → ℕ) : List (Fin 4) → Miss → ℕ
  | [], D => raw D
  | i :: is, D => if i ∈ D then unpack raw is D
    else unpack raw is D - unpack raw is (insert i D)

variable {X : Type} (samples : Finset X) (miss : X → Miss) (weight : X → ℕ)

def inclusive (D : Miss) :=
  ∑ x ∈ samples, if D ⊆ miss x then weight x else 0

def agrees (D E : Miss) (is : List (Fin 4)) : Prop :=
  D ⊆ E ∧ ∀ i ∈ is, i ∈ E → i ∈ D

theorem partial_count (is : List (Fin 4)) (nd : is.Nodup) (D : Miss) :
    unpack (inclusive samples miss weight) is D =
    ∑ x ∈ samples, if agrees D (miss x) is then weight x else 0 := by
  induction is generalizing D with
  | nil => simp [unpack,inclusive,agrees]
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    rw [unpack,ih hn]
    split
    · next hd =>
      refine sum_congr rfl fun x _ => ?_
      simp [agrees,hd]
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · next hd =>
      rw [ih hn]
      refine Nat.sub_eq_of_eq_add ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have ins : agrees (insert i D) (miss x) is ↔ i ∈ miss x ∧ agrees D (miss x) is := by
        simp only [agrees,insert_subset_iff]
        refine ⟨fun h => ⟨h.1.1,h.1.2,?_⟩,fun h => ⟨⟨h.1,h.2.1⟩,?_⟩⟩
        · intro a ha hx
          exact (mem_insert.mp (h.2 a ha hx)).resolve_left (by rintro rfl; contradiction)
        · exact fun a ha hx => mem_insert_of_mem (h.2.2 a ha hx)
      rw [ins]
      by_cases hx : i ∈ miss x <;> simp [agrees,hx,hd] <;>
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem exact_count (D : Miss) :
    unpack (inclusive samples miss weight) [0,1,2,3] D =
      ∑ x ∈ samples, if miss x = D then weight x else 0 := by
  rw [partial_count _ _ _ _ (by decide)]
  refine sum_congr rfl fun x _ => ?_
  have all (i : Fin 4) : i ∈ [0,1,2,3] := by fin_cases i <;> decide
  have eq : agrees D (miss x) [0,1,2,3] ↔ miss x = D := by
    exact ⟨fun h => Subset.antisymm (fun i hi => h.2 i (all i) hi) h.1,
      fun h => by rw [h]; exact ⟨Subset.rfl,fun _ _ hi => hi⟩⟩
  rw [eq]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem charge (p : Miss → ℚ) :
    (∑ D : Miss, (unpack (inclusive samples miss weight) [0,1,2,3] D : ℚ) * p D) =
      ∑ x ∈ samples, (weight x : ℚ) * p (miss x) := by
  simp only [exact_count,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_mul]

theorem rounded (p : Miss → ℚ) (hp : ∀ D, 0 ≤ p D) (d : ℕ) (hd : 0 < d) :
    (∑ x ∈ samples, (weight x : ℚ) * p (miss x)) / d ≤
      ∑ D : Miss, roundLaw (unpack (inclusive samples miss weight) [0,1,2,3] D) d * p D := by
  rw [← charge,sum_div]
  refine sum_le_sum fun D _ => ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (roundLaw_ge _ _ hd) (hp D)

theorem payment (L : Law) (f : Option (Fin 4)) (i h : SweepMatrix.FirstState) (m : Fin 15)
    (ok : L.feasible f i h m)
    (counts : L.count f i.1 h.1 (m.val-must f) =
      unpack (inclusive samples miss weight) [0,1,2,3])
    (p : Miss → ℚ) (hp : ∀ D, 0 ≤ p D) :
    (((L.price i.2 - i.1.val).descFactorial (m.val-must f) : ℕ) : ℚ) *
      ((∑ x ∈ samples, (weight x : ℚ) * p (miss x)) /
        denominator L.words i.1.val m.val f) ≤
      ∑ D : Miss, L.pay f i h m D * p D := by
  have hd : 0 < denominator L.words i.1.val m.val f := by
    have hw := L.positive
    have hf := Nat.factorial_pos (m.val-must f)
    unfold denominator
    positivity
  simp only [Law.pay,if_pos ok,counts,mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (rounded samples miss weight p hp _ hd) (Nat.cast_nonneg _)

end Masks

#print axioms Masks.exact_count
#print axioms Masks.rounded
#print axioms Masks.payment
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
