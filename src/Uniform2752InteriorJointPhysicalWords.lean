import Uniform2752InteriorJointWordCover

/-! JointPhysicalWords2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch Law Sites
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {k : Fin 3} {q : ℕ} (I : Finset (Fin q)) (R : Core k)
variable {J : Type} [Fintype J] (D : Intervals J (Fin q) 45)
  (W : ∀ i, Fin (Event.width k) → Bits (D.len i) → Prop)
open _root_.Alias29.Digest (Ticket)

theorem lastTurn (k : Fin 3) (x : Ticket) (j : Fin 45) :
    let o := (splitVector k x).1
    lastBit (o.2.1.1,o.1.2) j = Event.turn x j.val := by
  intro o
  change Fin.snoc (α := fun _ => Bool) (fun i : Fin 44 => Event.turn x i.val)
    (Event.turn x 44) j = _
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp

theorem actualRead (k : Fin 3) (a : Bucket q) (r : Ticket) (i : J) :
    tapePiece D (splitAll k q (a,r)).1 i =
      read (Event.path k (a (D.label i))) (D.start i) (D.len i) := by
  funext j
  exact lastTurn k (a (D.label i)) (D.slot ⟨i,j⟩).2

theorem actualEndpoint (k : Fin 3) (a : Bucket q) (r : Ticket) (i : J) :
    let p := Event.path k (a (D.label i))
    endpoint (p.site (D.start i)).val (D.len i) (tapePiece D (splitAll k q (a,r)).1 i) =
      (p.site (D.start i+D.len i)).val := by
  intro p
  rw [actualRead]
  exact (position p _ _).symm

theorem actualPass (a : Bucket q) (r : Ticket) (init : centersAt k a r 0 = I)
    (target : (draw k r).1 = R)
    (words : ∀ i, W i (Event.owner k (a (D.label i)))
      (read (Event.path k (a (D.label i))) (D.start i) (D.len i))) :
    passesWords I R D W (splitAll k q (a,r)).1 := by
  refine ⟨target,?_,?_⟩
  · intro l
    change Event.owner k (a l) = R.1 ↔ l ∈ I
    rw [← target,← init,startsSite]
    simp only [Boundary.centerSet,mem_filter,mem_univ,true_and] <;> rfl
  intro i
  rw [actualRead]
  exact words i

#print axioms lastTurn
#print axioms actualRead
#print axioms actualEndpoint
#print axioms actualPass
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
