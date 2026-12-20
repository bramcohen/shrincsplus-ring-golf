import Uniform2754HighSourceOrderedEventOrdSourcePass
import Uniform2754HighSourceOrderedEventOrdSourceCovered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source.Code.Assignment.Pass
variable {charges : ℕ} {plans : Plans charges} {c : Clock} {r : Assignment}
  {f : Bill.Fields} (h : r.Pass c f plans)

def perm (h : r.Pass c f plans) : Equiv.Perm (Fin f.m) :=
  let e : Fin f.m → Fin f.m := fun i => ⟨r.pick i.val,h.lt i.val i.isLt⟩
  have hi : Function.Injective e := by
    intro i j he
    apply Fin.ext
    have hh : r.pick i.val = r.pick j.val := congrArg Fin.val he
    exact (h.inv _ i.isLt).symm.trans ((congrArg r.back hh).trans (h.inv _ j.isLt))
  Equiv.ofBijective e (Finite.injective_iff_bijective.mp hi)

include h

theorem sites (i : ℕ) (hi : i < f.m) : Admissible (r.site i) := by
  have hh := h.ok i hi
  simpa only [proper,decide_eq_true_eq,Admissible] using hh

theorem rates (i : Fin f.m) (d : ℕ) (hd : d < 4) :
    c.rate d (r.site (h.perm i).val) false ≤ f.alpha i.val d ∧
    c.rate d (r.site (h.perm i).val) true ≤ f.beta i.val d := by
  have hh := h.rate _ i.isLt d hd
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh

#print axioms rates
end Packed.Markers.Source.Code.Assignment.Pass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
