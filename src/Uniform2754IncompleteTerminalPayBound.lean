import Uniform2754IncompleteTerminalCenterPrice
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
open _root_.Uniform2754.IncompleteEndFold (payKernel lin)

def centerKeys (S U : Finset (Fin n)) :=
  (range 29).sigma fun m => (range ((S ∩ U).card+1)).sigma fun d => splits S U m d

def centerBill (p : ℚ≥0 × ℚ≥0) (F : FoldState → ℚ≥0) (S U K : Finset (Fin n)) :=
  centerPrice p K U * (factor (S \ K).card ((S \ K) ∩ U).card *
    (F (endState K (S \ K) U) : ℚ))

theorem centerSumLe (p : ℚ≥0 × ℚ≥0) (F : FoldState → ℚ≥0) (S U : Finset (Fin n)) :
    ∑ z ∈ centerKeys S U, centerBill p F S U z.2.2 ≤
      factor S.card (S ∩ U).card * (payKernel 28 p F (endState ∅ S U) : ℚ) := by
  simp only [payKernel,endState,card_empty,if_true,centerKeys,sum_sigma,NNRat.cast_sum]
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  apply sumSplits _ _ _ _ _ _ (by positivity)
  intro K h
  obtain ⟨sub,sz,marks,_,rest,left⟩ := splitSizes h
  have hi : m ≤ S.card := sz ▸ card_le_card sub
  rw [centerBill,centerPriceEq,endState,sz,marks,rest,left]
  erw [if_pos hi,NNRat.cast_mul]
  exact le_of_eq (by ring)

theorem payBound {X : Type} (p : ℚ≥0 × ℚ≥0) (F : FoldState → ℚ≥0)
    (S U : Finset (Fin n)) (small : n ≤ 28)
    (A : Finset X) (f : X → ℚ) (nn : ∀ x ∈ A, 0 ≤ f x)
    (P : X → Finset (Fin n) → Prop) (cov : ∀ x ∈ A, ∃ K ⊆ S, P x K)
    (bound : ∀ K ⊆ S, ∀ D ⊆ A, (∀ x ∈ D, P x K) →
      ∑ x ∈ D, f x ≤ centerBill p F S U K) :
    ∑ x ∈ A, f x ≤ factor S.card (S ∩ U).card *
      (payKernel 28 p F (endState ∅ S U) : ℚ) := by
  refine le_trans ?_ (centerSumLe p F S U)
  apply chargeCover A _ _ _ (fun x z => P x z.2.2) nn
  · intro x hx
    obtain ⟨K,sub,h⟩ := cov x hx
    have le : K.card ≤ 28 := (card_le_univ _).trans (by simpa using small)
    exact ⟨⟨K.card,(K ∩ U).card,K⟩,mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),
      (mem_sigma.mp (rowChoice (u:=U) sub)).2⟩,h⟩
  intro z hz
  exact bound _ (splitSizes (mem_sigma.mp (mem_sigma.mp hz).2).2).1

#print axioms payBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
