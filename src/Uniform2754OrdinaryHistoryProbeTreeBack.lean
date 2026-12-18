import Uniform2754OrdinaryHistoryProbeTreeCones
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

theorem back (h : coneOf (w.site t) (m-t) y) (st : s ≤ t) (tm : t ≤ m) :
    coneOf (w.site s) (m-s) y := by
  induction st with
  | refl => exact h
  | @step i hst ih =>
    rw [w.follows] at h
    have u := stepUp h
    rw [show m-(i+1)+1=m-i by omega] at u
    exact ih u (by omega)

def sideCone (w : Path) (t s : ℕ) (y : Site) := t ≤ s ∧ coneOf (Sibling w t) (s-t) y
theorem laterCone (e : sideCone w t m y) (h : s < t) :
    coneOf (w.site (s+1)) (m-s) y := by
  obtain ⟨lo,g⟩ := e
  have v : coneOf (w.site t) (m+1-t) y := by
    rw [show m+1-t=m-t+1 by omega]
    exact stepUp g
  have u := back (s:=s+1) v (by omega) (by omega)
  simpa using u

theorem notBoth (lo : 36 ≤ s) (hi : m ≤ 45) (e : sideCone w s m y)
    (g : coneOf (w.site (s+1)) (m-s) y) : False := by
  rw [w.follows] at g
  exact separate (by omega) g e.2

theorem oneSide (ls : 36 ≤ s) (lt : 36 ≤ t) (hi : m ≤ 45) (e : sideCone w s m y)
    (g : sideCone w t m y) : s=t := by
  rcases lt_trichotomy s t with p|p|p
  · exact False.elim (notBoth ls hi e (laterCone g p))
  · exact p
  exact False.elim (notBoth lt hi g (laterCone e p))
#print axioms oneSide
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
