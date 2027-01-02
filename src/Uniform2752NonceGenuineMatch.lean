import Uniform2752NonceMatching
import Uniform2752NoncePointOffers

/-! NonceGenuineSwap2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open _root_.Alias29.U2754.Images (request Address RawTable install select scatter untouched)
open _root_.Alias29.Images.FieldTree (packHdr0)
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000
variable {D : Finset Query} (sk : SecretKey)

abbrev Index := Loc ⊕ Message

def genuineAt (q : D) : Index → Prop
  | .inl l => form l = .seed ∧ q.val = deepQuery (seedCell sk l)
  | .inr m => q.val = saltQuery sk m

theorem seedTag (l : Loc) : (deepQuery (seedCell sk l)).2.toNat % 256 = 231 := by
  rw [← encode_eq,deep_low]

theorem saltTag (m : Message) : (saltQuery sk m).2.toNat % 256 = 2 := by
  rw [salt_value]
  omega

theorem apart (l : Loc) (m : Message) : deepQuery (seedCell sk l) ≠ saltQuery sk m := by
  intro e
  have tag := seedTag sk l
  rw [e,saltTag] at tag
  contradiction

theorem uniqueIndex {q : D} {i j : Index} (a : genuineAt sk q i) (b : genuineAt sk q j) :
    i = j := by
  cases i with
  | inl l =>
    cases j with
    | inl k =>
      have eq := a.2.symm.trans b.2
      have same : seedCell sk l = seedCell sk k := by
        apply cell_inj
        rw [encode_eq,encode_eq,eq]
      exact congrArg Sum.inl (congrArg Prod.fst same)
    | inr m => exact (apart sk l m (a.2.symm.trans b)).elim
  | inr m =>
    cases j with
    | inl l => exact (apart sk l m (b.2.symm.trans a)).elim
    | inr n =>
      change q.val = saltQuery sk m at a
      change q.val = saltQuery sk n at b
      have eq := a.symm.trans b
      have x := (saltWire sk m).2.2
      rw [eq,(saltWire sk n).2.2] at x
      exact congrArg Sum.inr x.symm

def matching (D : Finset Query) : Matching (↥D) Index where
  rel := genuineAt sk
  index := fun a b => uniqueIndex sk a b
  query := by
    intro q r i a b
    apply Subtype.ext
    cases i with
    | inl l => exact a.2.trans b.2.symm
    | inr m =>
      change q.val = saltQuery sk m at a
      change r.val = saltQuery sk m at b
      exact a.trans b.symm

theorem matchedGen {q : D} {i : Index} (e : (matching sk D).rel q i) : Gen sk q.val := by
  change genuineAt sk q i at e
  cases i with
  | inl l =>
    rw [e.2]
    exact seed_gen sk l e.1
  | inr m =>
    change q.val = saltQuery sk m at e
    rw [e]
    exact (saltWire sk m).2.1

#print axioms seedTag
#print axioms saltTag
#print axioms apart
#print axioms uniqueIndex
#print axioms matchedGen
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
