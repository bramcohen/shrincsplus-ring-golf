import Uniform2754IncompleteTerminalStageBill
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
open _root_.Uniform2754.IncompleteEndFold (lin)

def centerPrice (p : ℚ≥0 × ℚ≥0) (K U : Finset (Fin n)) : ℚ :=
  ∏ i ∈ K, if i ∈ U then (p.2 : ℚ) else (p.1 : ℚ)

theorem centerPowers (p : ℚ≥0 × ℚ≥0) (K U : Finset (Fin n)) :
    centerPrice p K U = (p.1 : ℚ)^(K.card-(K ∩ U).card) * (p.2 : ℚ)^(K ∩ U).card := by
  have a := card_sdiff_add_card_inter K U
  have b : K \ (K ∩ U) = K \ U := by ext; simp
  unfold centerPrice
  rw [←prod_sdiff (show K ∩ U ⊆ K from inter_subset_left),b,
    prod_congr rfl (show ∀ i ∈ K \ U, (if i ∈ U then (p.2 : ℚ) else (p.1 : ℚ)) = p.1 from
      fun _ hi => if_neg (mem_sdiff.mp hi).2),
    prod_congr rfl (show ∀ i ∈ K ∩ U, (if i ∈ U then (p.2 : ℚ) else (p.1 : ℚ)) = p.2 from
      fun _ hi => if_pos (mem_inter.mp hi).2),
    prod_const,prod_const,show (K \ U).card = K.card-(K ∩ U).card by omega]

theorem centerPriceEq (p : ℚ≥0 × ℚ≥0) (K U : Finset (Fin n)) :
    centerPrice p K U = factor K.card (K ∩ U).card *
      (lin (K.card.factorial : ℚ≥0)⁻¹ p K.card K.card (K ∩ U).card : ℚ) := by
  have a := GuardTile.chooseFact (show (K ∩ U).card ≤ K.card from card_le_card inter_subset_left)
  have eq : ((K.card.choose (K ∩ U).card : ℚ) * (K ∩ U).card.factorial *
      (K.card-(K ∩ U).card).factorial) * (K.card.factorial : ℚ)⁻¹ = 1 := by
    rw [a,mul_inv_cancel₀ (by positivity)]
  rw [centerPowers,lin,if_pos rfl]
  simp only [factor,NNRat.cast_mul,NNRat.cast_inv,NNRat.cast_natCast,NNRat.cast_pow]
  conv_lhs => rw [←one_mul (_ * _),←eq]
  ring

#print axioms centerPriceEq
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
