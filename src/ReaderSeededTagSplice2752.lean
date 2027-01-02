import Uniform2752NonceCleanTag
import ReaderInstalledDeep2752

/-! The inverse shift on a seeded tag's visible table. See ReaderSeededTagSplice2752.md. -/
namespace Uniform2752.Reader.ConcreteKernel
open ShrincsGolf
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (ringQuery ring_low DCell deepQuery deep_low cellVal)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (U labels_eq msg_low packet)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2752.Reader.QuarterShift
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

private theorem messageCoordinate_low {q : Query} (held : q ∈ msgCoordinates) :
    q.2.toNat % 256 = 3 := by
  unfold msgCoordinates at held
  obtain ⟨rm, _, eq⟩ := Finset.mem_image.mp held
  rw [← eq]
  exact msg_low rm.2 rm.1

private theorem deepQuery_off_message (c : DCell) : deepQuery c ∉ msgCoordinates := by
  have fits : cellVal c < 2 ^ 512 := (Bottom.packet _ _ _ _ _ _).isLt
  intro held
  have low := messageCoordinate_low held
  have deep : (deepQuery c).2.toNat % 256 = 231 := by
    simp only [deepQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, deep_low]
  omega

private theorem ringQuery_off_message (q : Query) (held : q ∈ msgCoordinates) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
  rintro ⟨r, _, rfl⟩
  have low := messageCoordinate_low held
  have ring : (ringQuery r).2.toNat % 256 = 231 := by
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low]
  omega

variable {D : Finset Query} (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256)

private theorem extend_mask_splice_off_message (q : Query) (off : q ∉ msgCoordinates) :
    extend D ∅ (Uniform2752.Reader.PM.mask h) q =
      extend D ∅ (Uniform2752.Reader.PM.mask (spliceMsg h dummy)) q := by
  by_cases mem : q ∈ D
  · by_cases quarter : ∃ r, isQuarter r ∧ ringQuery r = q
    · simp only [extend, dif_pos mem, Uniform2752.Reader.PM.mask, if_pos quarter]
    · simp only [extend, dif_pos mem, Uniform2752.Reader.PM.mask, if_neg quarter, spliceMsg, dif_neg off]
  · simp only [extend, dif_neg mem]

theorem deepZeros_spliceMsg : deepZeros D S (spliceMsg h dummy) = deepZeros D S h := by
  have eq : U S (extend D ∅ (Uniform2752.Reader.PM.mask h)) =
      U S (extend D ∅ (Uniform2752.Reader.PM.mask (spliceMsg h dummy))) := by
    apply labels_eq
    intro l _ _
    apply extend_mask_splice_off_message
    exact deepQuery_off_message _
  funext p i
  simp only [deepZeros, eq]

theorem phiShift_spliceMsg :
    phiShift D book S (spliceMsg h dummy) = spliceMsg (phiShift D book S h) dummy := by
  funext q
  change (spliceMsg h dummy) (cellSwap book (deepZeros D S (spliceMsg h dummy)) q) =
    spliceMsg (phiShift D book S h) dummy q
  rw [deepZeros_spliceMsg]
  by_cases held : q.val ∈ msgCoordinates
  · rw [cellSwap_off_quarter book _ q (ringQuery_off_message q.val held)]
    simp only [spliceMsg, dif_pos held]
  · have off : (cellSwap book (deepZeros D S h) q).val ∉ msgCoordinates := by
      intro miss
      let r := cellSwap book (deepZeros D S h) q
      have stay : cellSwap book (deepZeros D S h) r = r :=
        cellSwap_off_quarter book _ r (ringQuery_off_message r.val miss)
      have back : cellSwap book (deepZeros D S h) r = q :=
        cellSwap_involutive book (deepZeros D S h) q
      apply held
      rw [back.symm.trans stay]
      exact miss
    simp only [spliceMsg, dif_neg held, dif_neg off, phiShift]

theorem phiShift_spliced_inverse :
    phiShift D book S (spliceMsg (phiShift D book S h) dummy) = spliceMsg h dummy := by
  rw [phiShift_spliceMsg, phiShift_involutive D book S h]

#print axioms deepZeros_spliceMsg
#print axioms phiShift_spliceMsg
#print axioms phiShift_spliced_inverse
end
end Uniform2752.Reader.ConcreteKernel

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
