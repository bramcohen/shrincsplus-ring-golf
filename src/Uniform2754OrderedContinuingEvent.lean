import Uniform2754OrderedContinuing
import Uniform2754OrderedEarlyGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

theorem actual (k : Fin 3) (n s : ℕ) (a : Bucket n) (x : Ticket)
    (reg : Event.regular k a x) :
    checkFrom s (routeOf k (draw k x).1) (fun i => routeOf k (draw k (a i)).1)
      ((drawAll k (Fin n) a).2.1,(draw k x).2.1)
      (draw k x).2.2.1 (fun i => (draw k (a i)).2.2.1) := by
  unfold checkFrom
  simp only [Reentry.Partial.restore,sameEnd]
  refine ⟨?_,reg.2⟩
  intro t _ hi
  rcases reg.1 t hi with h|⟨i,e,r⟩
  · exact Or.inl h
  exact Or.inr (Or.inr ⟨i,e,r⟩)

theorem cutCheck (k : Fin 3) (n s : ℕ) (P : Occurrence)
    (req : ∀ a x, P k n a x → Event.regular k a x)
    (z : Core k) (a : Fin n → Core k) (r : Ranks (Fin n)) (e : Cut.Extras k n)
    (h : Cut.event k n P z a r e) :
    checkFrom s (routeOf k z) (routeOf k ∘ a) r e.2.1 e.1.2 := by
  let u := (Cut.reorder k n).symm (z,a,r,e)
  have t := actual k n s u.1 u.2 (req _ _ h)
  have eq : (Cut.reorder k n) u = (z,a,r,e) := Equiv.apply_symm_apply _ _
  let F := fun y : Cut.Sample k n =>
    checkFrom s (routeOf k y.1) (routeOf k ∘ y.2.1) y.2.2.1 y.2.2.2.2.1 y.2.2.2.1.2
  change F (z,a,r,e)
  rw [←eq]
  exact t
#print axioms cutCheck
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
