import Uniform2754ChainLateProofDpCompatible
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

structure Transition (n : ℕ) where
  restart : Finset (Fin n)
  eligible : Finset (Fin n)
  live : Finset (Fin n)
  pair : Option (Bool → Fin n)
  history : Hist

variable (t : ℕ) (b : Node n j) (g : Transition n)

def revealed := b.live ∪ g.restart ∪ pairSet g.pair

def child (d : Sample n j) : Node n j :=
  ⟨⟨pathPrefix k d.1 (t+1),
    fun i => if i ∈ revealed b g then pathPrefix k (d.2.1 i) (t+1) else b.cell.lane i,
    fun u => if u.val = t then (b.live,g.restart) else b.cell.trace u,
    fun u => if u = t then g.eligible else b.cell.mask u⟩,g.live,g.pair,g.history⟩

theorem common_prefix {x y z : Ticket} (a : pathPrefix k x t z) (c : pathPrefix k y t z) :
    pathPrefix k x t = pathPrefix k y t := by
  funext v
  apply propext
  exact ⟨fun h i m => (h i m).trans ((a i m).symm.trans (c i m)),
    fun h i m => (h i m).trans ((c i m).symm.trans (a i m))⟩

theorem child_overlap (d e : Sample n j) (x : Ticket) (y : Bucket n)
    (a : inside (child k t b g d).cell.target (child k t b g d).cell.lane x y)
    (c : inside (child k t b g e).cell.target (child k t b g e).cell.lane x y) :
    child k t b g d = child k t b g e := by
  have target := common_prefix k (t+1) (x:=d.1) (y:=e.1) (z:=x) a.1 c.1
  have lanes : (child k t b g d).cell.lane = (child k t b g e).cell.lane := by
    funext i
    have l := a.2 i
    have r := c.2 i
    by_cases m : i ∈ revealed b g
    · simp only [child,if_pos m] at l r ⊢
      exact common_prefix k (t+1) l r
    · simp only [child,if_neg m]
  simp only [child] at lanes ⊢
  rw [target,lanes]

theorem child_within (d : Sample n j) (h : withinCell t b.cell d)
    (z : ∀ ht : t < j+1, d.2.2.1 ⟨t,ht⟩ = (b.live,g.restart))
    (m : d.2.2.2 t = g.eligible) : withinCell (t+1) (child k t b g d).cell d := by
  refine ⟨⟨fun _ _ => rfl,?_⟩,?_,?_⟩
  · intro i
    simp only [child]
    split
    · exact fun _ _ => rfl
    · exact h.1.2 i
  · rintro ⟨u,hu⟩ lt
    change u < t+1 at lt
    simp only [child]
    by_cases e : u = t
    · subst u
      rw [if_pos rfl]
      exact z hu
    · rw [if_neg e]
      exact h.2.1 ⟨u,hu⟩ (by simpa using (show u < t by omega))
  · intro u lt
    simp only [child]
    split
    next e => exact e.symm ▸ m
    next => exact h.2.2 u (by omega)

#print axioms child_overlap
#print axioms child_within
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
