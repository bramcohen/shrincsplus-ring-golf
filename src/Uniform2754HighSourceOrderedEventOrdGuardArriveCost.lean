import Uniform2754HighSourceOrderedEventOrdGuardArrival

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
variable (k : Fin 3) (x z : Ticket)

def entering (y : Ticket) :=
  parentEvent k x z y ∧ (finalDraw y).1 = !(Event.turn x 44)

theorem entering_draw (τ : Residual) :
    probability (fun y => entering k x z y ∧ (finalDraw y).2 = τ) =
      probability (parentEvent k x z) / 1020 := by
  rw [←parent_draw k x z (!(Event.turn x 44),τ)]
  apply prob_congr
  intro y
  simp only [entering,and_assoc,Prod.ext_iff]

theorem entering_cost (s : Finset (Fin 3)) :
    probability (fun y => entering k x z y ∧ arrivalAtoms k x (finalDraw y).2 = s) ≤
    probability (kept k x z) * (arrivalLaw k x s / 2048) := by
  rw [←prob_partition (entering k x z) (fun y => (finalDraw y).2) (fun τ => arrivalAtoms k x τ = s)]
  simp only [entering_draw]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  unfold arrivalLaw
  have h := mul_le_mul_of_nonneg_left (parent_bound k x z)
    (Nat.cast_nonneg (α := ℚ) (univ.filter (fun τ => arrivalAtoms k x τ = s)).card)
  linarith

theorem mid_bound (ho : ¬onS k x z 44) (s : Finset (Fin 3)) :
    probability (fun y => kept k x z y ∧
      (Event.terminal k y).mid = (Event.terminal k x).mid ∧
      ¬outer (Event.terminal k y) (Event.terminal k x) ∧
      relaxed (Event.terminal k y) (Event.terminal k x) = s) ≤
    probability (kept k x z) * (arrivalLaw k x s / 2048) := by
  apply le_trans _ (entering_cost k x z s)
  apply probMono
  rintro y ⟨hy,he,hr,hs⟩
  have hn : ¬onS k x y 44 := fun h => ho ((hy.2.2 _ le_rfl).mp h)
  have ha : onS k x y (44+1) := he
  refine ⟨⟨⟨hy,hn,?_⟩,arrival_bit k x y 44 hn ha⟩,?_⟩
  · change Pair (Event.terminal k y).x (Event.terminal k x).mid
    rw [←he]
    exact pair_self _ _
  exact (arrival_identify k x y he hr).symm.trans hs

#print axioms mid_bound
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
