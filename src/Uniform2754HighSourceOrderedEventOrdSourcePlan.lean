import Uniform2754HighSourceOrderedEventOrdSourcePlane
import Uniform2754HighSourceOrderedEventOrdSourceSelected

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
variable {charges : ℕ} (a : Code.Site)

theorem plane_bound {g v q j d k t : ℕ} (ha : a.age ≤ 6) (hg : g < a.age+10)
    (hG : a.age < a.G) (hc : Compatible a.tc a.G g v) (hj : j < 26)
    (he : chargeTest q (Code.field charges 96 j))
    (plan : Code.Plane d k t charges) (hd : d = first a.age g)
    (hk : k = level a.age g) (ht : t = lengthAt a.age g)
    (hs : plan.sel.accepts (a.start g) (a.shift g) = true) (depth : ℕ) :
    min 1 (siblingCost a.age g v a.x (charge (4*(q:ℚ)/2048) depth)) ≤
      ((plan.sel.choose (a.start g) (a.shift g)).price j : ℚ)/2^48 := by
  subst d k t
  exact selected plan.rows plan.sel ha hg hG hc hj he (x := a.x) hs depth

theorem plan_bound (plans : Code.Plans charges) {g v q j : ℕ}
    (ha : a.age ≤ 6) (hg : g < a.age+10) (hG : a.age < a.G)
    (hc : Compatible a.tc a.G g v) (hj : j < 26)
    (he : chargeTest q (Code.field charges 96 j))
    (hs : Code.Plans.valid plans a g = true) (depth : ℕ) :
    min 1 (siblingCost a.age g v a.x (charge (4*(q:ℚ)/2048) depth)) ≤
      (Code.Plans.price plans a g j : ℚ)/2^48 := by
  let z : Fin 16 := ⟨a.gap g % 16,Nat.mod_lt _ (by decide)⟩
  have hz : z.val = g+6-a.age := Nat.mod_eq_of_lt (by unfold Code.Site.gap; omega)
  exact plane_bound a ha hg hG hc hj he (plans z) (by unfold first; omega)
    (by unfold level; omega) (by unfold lengthAt level; omega) hs depth

#print axioms plan_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
