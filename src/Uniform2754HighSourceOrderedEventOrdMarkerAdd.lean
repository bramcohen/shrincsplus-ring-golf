import Uniform2754HighSourceOrderedEventOrdMarkerTranslate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

theorem roll_add (R : Schedule) (f g : Value) (ds : List (Fin 4)) (s : State) :
    roll R (f+g) ds s = roll R f ds s + roll R g ds s := by
  induction ds generalizing s with
  | nil => cases s <;> rfl
  | cons d ds ih =>
    funext x n
    cases s <;> simp only [roll,tick,ih,Pi.add_apply,Rate.active] <;> ring

theorem roll_scale (R : Schedule) (a : ℚ) (f : Value) (ds : List (Fin 4)) (s : State) :
    roll R (a • f) ds s = a • roll R f ds s := by
  induction ds generalizing s with
  | nil => cases s <;> rfl
  | cons d ds ih =>
    funext x n
    cases s <;> simp only [roll,tick,ih,Pi.smul_apply,smul_eq_mul,Rate.active] <;> ring

theorem tick_active (d : Fin 4) (r : Rate) (p : Price) :
    tick d r p .active =
      (1-r.resolve-r.low) • p .active + r.resolve • move d (p .active) + r.arrive • p .companion :=
  rfl

theorem tick_other (d : Fin 4) (r : Rate) (p : Price) :
    tick d r p .companion =
      (r.scale/2) • move d (p .companion + p .spent) := by
  funext x n
  simp only [tick,Pi.smul_apply,smul_eq_mul,move,Pi.add_apply]
  ring

theorem tick_spent (d : Fin 4) (r : Rate) (p : Price) :
    tick d r p .spent = r.scale • p .spent := rfl

#print axioms roll_scale
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
