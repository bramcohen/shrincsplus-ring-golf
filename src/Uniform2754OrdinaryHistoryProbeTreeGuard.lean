import Uniform2754OrdinaryHistoryProbeTreeHits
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

theorem lateGuard (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    {b : Bool} (p : Pair (a.site 44) (step (w.site 44) b)) : 36+n ≤ 44 := by
  by_cases h : a.site 44=w.site 44
  · exact centerBefore f k (by decide) le_rfl h
  apply le_of_eq
  apply frontBefore f k (by decide) le_rfl
  rcases p with p|p <;> exact aliasNeeded h p.symm

theorem noGuard (e : Boundary) (time : 36+n=t+1+layer e)
    (pos : a.site (36+n)=parentAt e (Sibling w t)) (lo : 36 ≤ t) (hi : t < 44)
    (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    {g l : GuardWord} {i : Fin 4}
    (h : Masks.supplies (endAt a g) (endAt w l) i) : False := by
  have right {b : Bool} (p : Pair (a.site 44) (step (w.site 44) b)) : False := by
    have hit := bornPair e time pos (lateGuard f k p) p
    have r := back (s:=t+1) (m:=45) (t:=44) (w:=w) (y:=step (w.site 44) b)
      (stepDown (here _) b) (by omega) (by omega)
    exact notBoth lo (by decide) hit (by rw [show 44-t=45-(t+1) by omega];exact r)
  have ender {b c : Bool}
      (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) c)) : False := by
    rw [←a.follows] at p
    have hit := bornPair e time pos (by omega) p
    have r := back (s:=t+1) (m:=46) (t:=44) (w:=w) (y:=step (step (w.site 44) b) c)
      (stepDown (stepDown (here _) b) c) (by omega) (by omega)
    exact notBoth lo (by decide) hit (by rw [show 45-t=46-(t+1) by omega];exact r)
  have branch {b c d : Bool}
      (p : step (step (a.site 44) (a.dir 44)) d = step (step (w.site 44) b) c) :
      False := ender (p ▸ pairStep _ _)
  have side {b c : Bool} (p : step (a.site 44) b = step (w.site 44) c) : False :=
    right (p ▸ pairStep _ _)
  unfold Masks.supplies at h
  split at h
  · rcases h with h|⟨h,_⟩ <;> exact branch h
  split at h
  · rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact branch h
  rcases h with (h|⟨h,_⟩)|h
  · exact side h
  · exact side h
  exact ender h
#print axioms noGuard
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
