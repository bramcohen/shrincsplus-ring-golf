import Uniform2752NonceCleanTag
import ReaderQuarterSpliceInverse2752

/-! The inverse shift on a seeded tag's visible table. See ReaderSeededTagSplice2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf
open _root_.Alias29.U2752 (images2752)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Loc)
open Uniform2752.Reader.ConcreteKernel (cleanTab cleanTab_phiShift)
open Uniform2752.Reader.QuarterShift (phiShift)
open Physical (isQuarter)

noncomputable section
set_option autoImplicit false

variable {D : Finset Query} (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (b : TagRecord D)

def TagRecord.unshift : TagRecord D :=
  { b with spliced := phiShift D book S b.spliced }

theorem TagRecord.unshift_clean :
    cleanTab (b.unshift book S).spliced = cleanTab b.spliced :=
  cleanTab_phiShift book S b.spliced

theorem TagRecord.unshift_pair : (b.unshift book S).pair = b.pair := by
  unfold TagRecord.pair
  rw [TagRecord.unshift_clean] <;> rfl

theorem TagRecord.unshift_key : (b.unshift book S).key = b.key := by
  unfold TagRecord.key
  rw [TagRecord.unshift_clean, TagRecord.unshift_pair]

theorem TagRecord.unshift_carry : (b.unshift book S).carry = b.carry := by
  unfold TagRecord.carry
  rw [TagRecord.unshift_pair]

theorem tagLeaf_unshift {B : Type} (tags : B → TagRecord D) (seeds : B → Loc → BitVec 256)
    (desks : B → ReaderService.Desk images2752.sizes) (t : B) :
    tagLeaf (fun t => (tags t).unshift book (seeds t)) desks t = tagLeaf tags desks t := by
  simp only [tagLeaf, TagRecord.unshift_carry, TagRecord.unshift_key, TagRecord.unshift]

#print axioms TagRecord.unshift_clean
#print axioms TagRecord.unshift_pair
#print axioms TagRecord.unshift_key
#print axioms TagRecord.unshift_carry
#print axioms tagLeaf_unshift
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
