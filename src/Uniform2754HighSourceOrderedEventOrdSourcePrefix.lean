import Uniform2754HighSourceOrderedEventOrdSourceSegment

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows
namespace Segment
variable (s : Segment) (c : Clock) (a : Family) {charges : Nat} (plans : Plans charges)

theorem accepted (h : s.failures c a plans = 0)
    (p : Nat) (hl : s.lo ≤ p) (hu : p < s.lo+s.len)
    (t : Clock) (ht : c.Same t) (hm : a.m ≤ 8) (hq : t.q ≤ 53) (data : Bill.Fields) :
    (s.atPrefix p).failures t (a.project t data) plans = 0 := by
  unfold failures at h
  have he := Nat.add_eq_zero_iff.mp h
  have hi := acc_zero he.2 (show p-s.lo < s.len by omega)
  rw [Nat.add_sub_of_le hl] at hi
  exact Family.apply_cap (s.common c a he.1) (s.within c a plans p hi)
    (Nat.add_eq_zero_iff.mp hi).1 ht hm hq data

#print axioms accepted
end Segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
