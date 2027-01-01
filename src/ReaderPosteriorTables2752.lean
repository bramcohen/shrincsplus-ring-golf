import ReaderQuarterShift2752
import ReaderInstalledMessage2752
import Alias29ColumnMessage

/-! Cleaned tables for the posterior decoder. See ReaderPosteriorStatements2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg msg_inj)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (msg_low)
open Uniform2752.Reader.QuarterShift (phiShift phiShift_mask phiShift_off_quarter)
open scoped Classical
noncomputable section
set_option autoImplicit false

def msgCoordinates : Finset Query :=
  (Finset.univ : Finset (Salt × Message)).image (fun rm => msg rm.1 rm.2)

def msgIndex : (Salt × Message) ≃ ↥msgCoordinates :=
  Equiv.ofBijective
    (fun rm => ⟨msg rm.1 rm.2, Finset.mem_image.mpr ⟨rm, mem_univ _, rfl⟩⟩)
    (by
      constructor
      · intro x y eq
        have h := msg_inj (congrArg Subtype.val eq)
        exact Prod.ext h.1 h.2
      · rintro ⟨q, hq⟩
        obtain ⟨rm, _, eq⟩ := Finset.mem_image.mp hq
        exact ⟨rm, Subtype.ext eq⟩)

abbrev OffMessage (D : Finset Query) := {q : ↥D // q.val ∉ msgCoordinates}

variable {D : Finset Query}

def msgWords (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (h : Tables D) : Salt × Message → BitVec 256 :=
  fun rm => h ⟨msg rm.1 rm.2, present rm⟩

def tableMessageEquiv (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D) :
    Tables D ≃ ((OffMessage D → BitVec 256) × (Salt × Message → BitVec 256)) where
  toFun h := (fun q => h q.val, msgWords present h)
  invFun x q :=
    if held : q.val ∈ msgCoordinates then x.2 (msgIndex.symm ⟨q.val, held⟩)
    else x.1 ⟨q, held⟩
  left_inv h := by
    funext q
    by_cases held : q.val ∈ msgCoordinates
    · simp only [dif_pos held, msgWords]
      let rm := msgIndex.symm ⟨q.val, held⟩
      have eq : (⟨msg rm.1 rm.2, present rm⟩ : ↥D) = q :=
        Subtype.ext (congrArg Subtype.val (msgIndex.apply_symm_apply ⟨q.val, held⟩))
      exact congrArg h eq
    · simp only [dif_neg held]
  right_inv x := by
    apply Prod.ext
    · funext q
      exact dif_neg q.2
    · funext rm
      have held : msg rm.1 rm.2 ∈ msgCoordinates := (msgIndex rm).2
      simp only [msgWords, dif_pos held]
      change x.2 (msgIndex.symm (msgIndex rm)) = x.2 rm
      rw [Equiv.symm_apply_apply]

theorem msgWords_phiShift (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (h : Tables D) :
    msgWords present (phiShift D book S h) = msgWords present h := by
  funext rm
  unfold msgWords
  apply phiShift_off_quarter
  rintro ⟨r, _, eq⟩
  have ringLow : (ringQuery r).2.toNat % 256 = 231 := by
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound]
    exact ring_low r
  rw [eq, msg_low rm.2 rm.1] at ringLow
  contradiction

def spliceMsg (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    Tables D :=
  fun q => if held : q.val ∈ msgCoordinates then dummy ⟨q.val, held⟩ else h q

theorem spliceMsg_eq_iff
    (h y : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    spliceMsg h dummy = y ↔
      (∀ q : OffMessage D, h q.val = y q.val) ∧
      (∀ q : ↥D, ∀ held : q.val ∈ msgCoordinates, dummy ⟨q.val, held⟩ = y q) := by
  constructor
  · intro eq
    constructor
    · intro q
      simpa only [spliceMsg, dif_neg q.2] using congrFun eq q.val
    · intro q held
      simpa only [spliceMsg, dif_pos held] using congrFun eq q
  · rintro ⟨outside, inside⟩
    funext q
    by_cases held : q.val ∈ msgCoordinates
    · simpa only [spliceMsg, dif_pos held] using inside q held
    · simpa only [spliceMsg, dif_neg held] using outside ⟨q, held⟩

def cleanTab (h : Tables D) : Tables D :=
  fun q => if q.val.2.toNat % 256 = 3 then 0 else Uniform2752.Reader.PM.mask h q

theorem cleanTab_phiShift (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (h : Tables D) :
    cleanTab (phiShift D book S h) = cleanTab h := by
  funext q
  unfold cleanTab
  rw [phiShift_mask]

theorem cleanTab_spliceMsg (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    cleanTab (spliceMsg h dummy) = cleanTab h := by
  funext q
  by_cases low : q.val.2.toNat % 256 = 3
  · simp [cleanTab, low]
  · have off : q.val ∉ msgCoordinates := by
      intro held
      unfold msgCoordinates at held
      obtain ⟨rm, _, atq⟩ := Finset.mem_image.mp held
      have eq := congrArg (fun x : Query => x.2.toNat % 256) atq
      exact low (eq.symm.trans (msg_low rm.2 rm.1))
    simp [cleanTab, low, Uniform2752.Reader.PM.mask, spliceMsg, off]

#print axioms msgIndex
#print axioms tableMessageEquiv
#print axioms msgWords_phiShift
#print axioms spliceMsg_eq_iff
#print axioms cleanTab_phiShift
#print axioms cleanTab_spliceMsg
end
end Uniform2752.Reader.ConcreteKernel
