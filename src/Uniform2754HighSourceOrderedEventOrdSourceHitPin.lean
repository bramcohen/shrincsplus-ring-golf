import Uniform2754HighSourceOrderedEventOrdSourceHitTotal
import Uniform2754HighSourceOrderedEventOrdSourceLanding
import Uniform2754HighSourceOrderedEventOrdSourceCovered
import Uniform2754HighSourceTriple

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def pinCharge (u : Fin 3) (r : Ticket) (j a g x q depth : ℕ) (s : Ticket) : ℚ :=
  if g < a+10 then
    min 1 (hitTotal u (firstFrame u r j) (j+1) a g (targetChild u r j g)
      (1024+x) (charge (4*(q:ℚ)/2048) depth) s)
  else 0

theorem pin_average (u : Fin 3) (r : Ticket) {j a : ℕ} (hj : j ≤ 25) (ha : a ≤ 6)
    (g x q depth tc G : ℕ) :
    VisitBound.weight (occupied u r j (a,x)) (pinCharge u r j a g x q depth) ≤
      probability (occupied u r j (a,x)) *
        covered ⟨a,1024+x,tc,G⟩ g (targetChild u r j g) q depth := by
  unfold covered pinCharge
  dsimp only
  by_cases hg : g < a+10
  · simp only [hg,if_true]
    rw [mul_min_of_nonneg _ _ (probNN _)]
    apply le_min
    · rw [←weight_const]
      apply avgMono
      intro y
      split
      · exact min_le_left _ _
      exact le_rfl
    refine le_trans ?_ (total_average u (firstFrame u r j) (by omega : j+1+a+10 ≤ 46) ha hg _ _
      (charge_nn (by positivity) depth) _ ?_)
    · apply avgMono
      intro y
      split
      · exact min_le_right _ _
      exact le_rfl
    intro k _ s hs b
    unfold occupied
    dsimp only
    rw [Wide.start u s (j+1+a) b le_rfl (by omega)]
    exact hs
  simp only [hg,if_false,weight_const,le_refl]

#print axioms pin_average
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
