import Uniform2754ChainRadiusProofTag
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11500
variable {H : Type} [Fintype H] [DecidableEq H]
  {b u : ℕ} {g : H → Status} {w : Window}
namespace Duty
def taggedOriented (g : H → Status) (u b : ℕ) (x : Bits 4) (F : Scalar) (w : Window)
    (i j : Bool) (p : Pick H) :=
  ∑ d : Mask, let m := needMask i d
    base g u b (stencil b x) m
      (fun r z => avg (fun t => Masks.ind (matchesMask b d r z t)) *
        F (pending d) (paid j d) (fullStep w (Fintype.card H)
          (w.k+load p false+load p true) (stays r) (Refined.tag m r))) p /
            (radix b:ℚ)^Fintype.card H

theorem taggedCompress (h : Tagged b g w) (x : Bits 4) (i j : Bool) (p : Pick H)
    (v : weight g u b p ≠ 0) {F : Scalar} {L : Local H}
    (next : ∀ i j g v t,
      let W := fullStep w (Fintype.card H) (w.k+load p false+load p true) v t
      Tagged (b+1) g W → L i j g ≤ F i j W) :
    panel g u b x L i j p ≤ taggedOriented g u b x F w i j p := by
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  simp only [quoteWord]
  split
  · rename_i e
    subst p
    have t := h.step x l y v
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (next _ _ _ _ _ t) (nonnegAvg _)
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl
#print axioms taggedCompress
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
