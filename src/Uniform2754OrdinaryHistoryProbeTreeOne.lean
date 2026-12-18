import Uniform2754OrdinaryHistoryProbeTreeBorn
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

theorem childTrace (ys : List Bool) (l : s ≤ n) (h : n < s+ys.length) :
    ∃ y,Pair (trace ys s x n) y ∧ coneOf x (n+1-s) y := by
  induction ys generalizing s x with
  | nil => simp at h;omega
  | cons b ys ih =>
    rw [List.length_cons] at h
    rw [trace]
    split
    · rename_i g
      subst n
      rw [show s+1-s=0+1 by omega]
      exact ⟨_,incomingPair x b,stepDown (here x) _⟩
    obtain ⟨y,p,q⟩ := ih (s:=s+1) (x:=step x b) (by omega) (by omega)
    refine ⟨_,p,?_⟩
    rw [show n+1-s=n+1-(s+1)+1 by omega]
    exact stepUp q

theorem oneSlot (e : Boundary) (time : n=t+1+layer e) (atSite : a.site n = parentAt e (Sibling w t))
    (lo : 36 ≤ t) (low : 36 ≤ s) (high : n ≤ 45) (lt : s < n)
    (ys : List Bool) (len : ys.length=45-s)
    (p : a.site n=trace ys (s+1) (Sibling w s) n) :
    t=s := by
  obtain ⟨y,k,g⟩ := childTrace (s:=s+1) (n:=n) (x:=Sibling w s) ys (by omega) (by omega)
  rw [←p] at k
  exact oneSide lo low high (bornPair e time atSite le_rfl k) ⟨by omega,by simpa using g⟩
#print axioms oneSlot
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
