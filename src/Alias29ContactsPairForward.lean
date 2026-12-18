import Alias29ContactsPairPromote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11500
variable {H : Type} [Fintype H] [DecidableEq H]
  {b u : ℕ} {g : H → Status} {w : Window}
theorem compressExact (h : Fits b g w) (x : Bits 4) (i j : Bool) (p : Pick H)
    (v : weight g u b p ≠ 0) {F : Scalar} {L : Local H}
    (next : ∀ i j g v t,
      let W := advanceWindow w (Fintype.card H) (w.k+load p false+load p true) v t
      Fits (b+1) g W → L i j g ≤ F i j W) :
    panel g u b x L i j p ≤ oriented g u b x F w i j p := by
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
    have f : Flow b u g (picked y) :=
      ⟨h.reach,v,fun t => noIdle (y:=picked y t) (s:=g t) (u:=u) (f:=stencil b x)
        (l:=role l t) (List.get_mem ..),onlyFour y⟩
    have t := f.transition (actualFour y) h
    rw [moveCount h.reach f.idle,h.k] at t
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (next _ _ _ _ _ t) (nonnegAvg _)
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl

#print axioms compressExact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
