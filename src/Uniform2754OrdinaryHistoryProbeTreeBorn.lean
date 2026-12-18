import Uniform2754OrdinaryHistoryProbeTreeBack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
variable {w a : Path} {s t n m : ℕ} {x y : Site}

theorem origin (e : Boundary) (x : Site) (b : Bool) :
    coneOf x (layer e+1) (step (parentAt e x) b) := by
  have h := indexBound e
  have k : b.toNat  ≤  1 := by cases b <;> decide
  refine ⟨2*index e-1+b.toNat,by rw [pow_succ];omega,?_⟩
  simp only [step,parentAt,pow_succ]
  have f : x.val*(2^layer e*2)+(2*index e-1+b.toNat)+2049 =
       2*(x.val*2^layer e+index e+1024)+b.toNat := by
    rw [←mul_assoc, mul_comm (_*_) 2, mul_add 2 (_+_) 1024,mul_add 2 _ (index e)]
    omega
  rw [← Nat.add_mod_right (x.val*(2^layer e*2)+(2*index e-1+b.toNat)) 2049,f]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem born (e : Boundary) (time : n=t+1+layer e)
    (atSite : a.site n = parentAt e (Sibling w t)) (h : n ≤ m) (b : Bool) :
    sideCone w t m (step (a.site m) b) := by
  refine ⟨by omega,?_⟩
  induction h generalizing b with
  | refl =>
    rw [atSite,show n-t=layer e+1 by omega]
    exact origin e _ _
  | @step i l ih =>
    have hti : t ≤ i := le_trans (by omega : t ≤ n) l
    rw [a.follows,Nat.succ_sub hti]
    exact stepDown (ih _) _

theorem bornPair (e : Boundary) (time : n=t+1+layer e)
    (atSite : a.site n = parentAt e (Sibling w t)) (h : n ≤ m)
    (p : Pair (a.site m) y) : sideCone w t m y := by
  rcases p with p|p
  · exact p.symm ▸ born e time atSite h false
  exact p.symm ▸ born e time atSite h true
#print axioms bornPair
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
