import Uniform2754HighSourceOrderedEventOrdSourcePaymentCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem prior_of_units (a : Code.Site) {g m : ℕ} (hm : m < g)
    (b : Bool) (hp : 0 < a.units m b) : a.prior g = true := by
  induction g with
  | zero => omega
  | succ g ih =>
    rw [Code.Site.prior,Bool.or_eq_true]
    rcases Nat.lt_succ_iff.mp hm |>.eq_or_lt with rfl|hl
    · right
      apply decide_eq_true
      cases b <;> omega
    exact Or.inl (ih hl)

theorem positive_units (a : Code.Site) (k : ℕ) (hk : k ≤ 10) (b : Bool)
    (hp : allowed a.tc a.G (a.age+k) a.x (2^k) b) :
    a.units (a.age+k) b = 2^(48-(k+b.toNat)) := by
  rw [units_eq a _ (by omega) (by omega),Nat.add_sub_cancel_left]
  exact if_pos hp

#print axioms prior_of_units
#print axioms positive_units
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
