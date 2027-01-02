import Uniform2752InteriorJointFirstAway
import Uniform2752InteriorJointRetainedWitness

/-! JointFirstAway2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}
variable (y : Desc k q)
abbrev FirstIndex := ↥y.largeArcs ⊕ Fin y.smallSeq.1.val

def firstPair : FirstIndex y → ℕ × ℤ
  | .inl x => (x.val.1.val,x.val.2.val)
  | .inr i => (6+(y.smallSeq.2.1 i).1.val,(y.smallSeq.2.1 i).2.val)

theorem firstLimit8 (i : FirstIndex y) : (firstPair y i).1 ≤ 8 := by
  cases i with
  | inl x => exact Nat.le_trans (Nat.le_of_lt x.val.1.isLt) (by decide)
  | inr j =>
    change 6+(y.smallSeq.2.1 j).1.val ≤ 8
    omega

theorem firstPairInj : Function.Injective (firstPair y) := by
  rintro (i|i) (j|j) h <;> simp only [firstPair,Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext (by omega))))
  · omega
  · omega
  · apply congrArg Sum.inr
    apply y.smallSeq.2.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def firstInto : FirstIndex y → FullIndex y
  | .inl x => .inl x
  | .inr i => .inr (.inl i)

theorem firstChosen (d : Recipe k q) (a : Bucket q) (r : Ticket)
    (L : FullIndex y → Fin q) (hit : ∀ i, activeRequest d y a r i (L i))
    (i : FirstIndex y) :
    d.firstFrame.marker (Event.tapes k a) (y.date.val+1) (firstPair y i).1
      (firstPair y i).2 (L (firstInto y i)) := by
  cases i <;> exact hit _

theorem firstNames (d : Recipe k q) (a : Bucket q) (r : Ticket)
    (L : FullIndex y → Fin q) (hit : ∀ i, activeRequest d y a r i (L i)) :
    Function.Injective (fun i => L (firstInto y i)) :=
  FrameOf.injectiveMarks (fun i => (firstPair y i).1) (fun i => (firstPair y i).2)
    _ (firstChosen y d a r L hit) (fun i => (firstLimit8 y i).trans (by decide)) (firstPairInj y)

#print axioms firstLimit8
#print axioms firstPairInj
#print axioms firstChosen
#print axioms firstNames
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
