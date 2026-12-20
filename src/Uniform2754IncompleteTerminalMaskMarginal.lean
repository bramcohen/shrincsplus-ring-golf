import Uniform2754IncompleteTerminalComparisonPrice
import Uniform2754IncompleteTerminalPair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteLaw (Spec spec32)

def aligned (A : Finset (Fin n)) (x : Fin n → Choice) {s : Finset (Fin n)}
    (m : MaskRow s) := ∀ i : s, i.val ∈ A → (m i).val = (x i.val).2

theorem alignedProduct (A : Finset (Fin n)) (x : Fin n → Choice) {s : Finset (Fin n)}
    (m : MaskRow s) :
    Masks.ind (aligned A x m) =
      ∏ i : s, Masks.ind (i.val ∈ A → (m i).val = (x i.val).2) := by
  exact Masks.allProduct _

theorem oneMask (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r) (j m : ℕ)
    (P : Prop) [Decidable P] (small : P → m < 16) :
    (∑ v : Fin 16, (S.comp j v.val : ℚ) * Masks.ind (P → v.val = m)) =
      if P then (S.comp j m : ℚ) else 1 := by
  by_cases h : P
  · rw [if_pos h,sum_eq_single (⟨m,small h⟩ : Fin 16)]
    · simp [Masks.ind]
    · intro v _ ne
      rw [Masks.ind,if_neg (fun e => ne (Fin.ext (e h))),mul_zero]
    simp
  simp only [Masks.ind,h,false_implies,if_true,mul_one,if_false]
  rw [Fin.sum_univ_eq_sum_range (fun z => (S.comp j z : ℚ)),←NNRat.cast_sum,
    S.comp_mass hc hr,NNRat.cast_one]

theorem marginal (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r) (j : ℕ)
    {s A : Finset (Fin n)} (sub : A ⊆ s) (x : Fin n → Choice)
    (sm : ∀ i ∈ A, (x i).2 < 16) :
    (S.fee j : ℚ) * (∑ m : MaskRow s,
      (∏ i, (S.comp j (m i).val : ℚ)) * Masks.ind (aligned A x m)) =
      comparisonPrice S j A x := by
  simp only [alignedProduct,←prod_mul_distrib]
  rw [←Fintype.prod_sum (κ:=fun _ : s => Fin 16)
    (fun i v => (S.comp j v.val : ℚ) * Masks.ind (i.val ∈ A → v.val = (x i.val).2))]
  unfold comparisonPrice
  congr 1
  calc
    _ = ∏ i : s, if i.val ∈ A then (S.comp j (x i.val).2 : ℚ) else 1 :=
      prod_congr rfl (fun i _ => oneMask S hc hr j _ _ (sm i.val))
    _ = ∏ i ∈ A, (S.comp j (x i).2 : ℚ) := by
      rw [←prod_subtype s (fun i => Iff.rfl)
        (fun i => if i ∈ A then (S.comp j (x i).2 : ℚ) else 1),
        ←prod_filter,show s.filter (fun i => i ∈ A) = A by ext; simp; exact fun h => sub h]

#print axioms marginal
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
