import Uniform2754HighSourceOrderedEventOrdSourceSupplement
import Uniform2754HighSourceOrderedEventOrdSourcePrefix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows
namespace Segment
variable (s : Segment) (c : Clock) (a : Family) {charges : Nat} (plans : Plans charges)

def surcharge :=
  acc (fun i => (s.atPrefix (s.lo+i)).supplement c a.basis) s.len

theorem verified (h : s.failures c a plans = 0) (he : s.surcharge c a = 0)
    (p : Nat) (hl : s.lo ≤ p) (hu : p < s.lo+s.len)
    (t : Clock) (ht : c.Same t) (hm : a.m ≤ 8) (hq : t.q ≤ 53) (data : Bill.Fields) :
    (s.atPrefix p).failures t (a.project t data) plans = 0 ∧
    (s.atPrefix p).supplement t (a.project t data) = 0 := by
  refine ⟨s.accepted c a plans h p hl hu t ht hm hq data,?_⟩
  unfold surcharge at he
  have hp := acc_zero he (show p-s.lo < s.len by omega)
  rw [Nat.add_sub_of_le hl,Assignment.supplement_eq _ _ _ ht] at hp
  exact hp

#print axioms verified
end Segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
