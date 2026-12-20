import Uniform2754HighSourceOrderedEventRatio
import Uniform2754HighSourceOrderedEventOrdGuardSites
import Uniform2754HighSourceOrderedEventOrdGuardOuter

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29 (step)
variable (k : Fin 3) (x z : Ticket)

theorem s_cost :
    probability (fun y => kept k x z y ∧ (Event.terminal k y).mid ≠ (Event.terminal k x).mid ∧
      GuardS (Event.terminal k y) (Event.terminal k x)) ≤ probability (kept k x z) * (2/2048) := by
  apply le_trans _ (turn_parent k x z (Event.turn x 44) (!(Event.turn x 45)))
  exact probMono fun _ h => ⟨h.1,h.2.1,guardS_pair h.2.2⟩

theorem t_cost :
    probability (fun y => kept k x z y ∧ (Event.terminal k y).mid ≠ (Event.terminal k x).mid ∧
      GuardT (Event.terminal k y) (Event.terminal k x)) ≤ probability (kept k x z) * (2/2048) := by
  apply le_trans _ (turn_parent k x z (Event.turn x 44) (Event.turn x 45))
  exact probMono fun _ h => ⟨h.1,h.2.1,guardT_pair h.2.2⟩

theorem opp_cost (ho : ¬onS k x z 44) :
    probability (fun y => kept k x z y ∧ Pair (Event.terminal k y).x (Event.terminal k x).opp) ≤
      probability (kept k x z) * (2/2048) := by
  obtain ⟨w,hw,h1,_⟩ := redirect x (!(Event.turn x 44)) false
  have ha := kept_parent k w z (by decide : 44 ≤ 44) (by decide)
  rw [redirect_log k x z hw] at ha
  apply le_trans _ ha
  apply probMono
  rintro y ⟨hy,hp⟩
  have he : (Event.path k w).site 45 = (Event.terminal k x).opp := by
    rw [(Event.path k w).follows 44,low_site k hw (by decide : 44 ≤ 44)]
    exact congrArg _ h1
  refine ⟨hy,?_,?_⟩
  · unfold onS
    rw [low_site k hw (by decide : 44 ≤ 44)]
    exact fun h => ho ((hy.2.2 _ le_rfl).mp h)
  rw [he]
  exact hp

theorem outer_cost (ho : ¬onS k x z 44) :
    probability (fun y => kept k x z y ∧ outer (Event.terminal k y) (Event.terminal k x)) ≤
      probability (kept k x z) * (4/2048) := by
  have hs := add_le_add (opp_cost k x z ho)
    (turn_parent k x z (!(Event.turn x 44)) (!(Event.turn x 44)))
  apply le_trans _ (hs.trans_eq (by ring))
  apply prob_or_le
  intro y hy
  rcases outer_parent hy.2 with h | h
  · exact Or.inl ⟨hy.1,h⟩
  exact Or.inr ⟨hy.1,h⟩

#print axioms outer_cost
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
