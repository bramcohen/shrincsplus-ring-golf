import Uniform2752ReaderPhysicalKinds
import Uniform2752ReaderPhysicalUpper
import Uniform2752ReaderPhysicalLower
import Uniform2754ImagesDomain
import ReaderGateDisj2752

/-! ReaderPlacementDesign2752 §2. Membership is propositional.
Finiteness comes from containment in the one-block book. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open ShrincsGolf Alias29.U2754.Images
open Alias29.U2752.PacketClassifier
open Short2755.Primary.RootGame.FitsCert
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
attribute [local irreducible] classifyQuery Bank.book

theorem finite_by_book (f : Query → Prop) (one : ∀ q, f q → q.1 = 0) :
    {q | f q}.Finite :=
  Bank.book.finite_toSet.subset (fun q h => Bank.included (one q h))

def finiteCells (f : Query → Prop) (one : ∀ q, f q → q.1 = 0) : Finset Query :=
  (finite_by_book f one).toFinset

theorem finiteCells_iff (f : Query → Prop) (one : ∀ q, f q → q.1 = 0) (q : Query) :
    q ∈ finiteCells f one ↔ f q := by
  rw [finiteCells, Set.Finite.mem_toFinset]
  rfl

structure UpperSet where
  chain : Query → Prop
  parsed : ∀ q, chain q → q.1 = 0 ∧ upperTag q.2.toNat
  keep : Query → Prop

def UpperSet.mem (a : UpperSet) (q : Query) :=
  a.chain q ∨ (a.keep q ∧ (treeKind (classifyQuery q) ∨ upperOffer q))

theorem UpperSet.header (a : UpperSet) (q : Query) (h : a.mem q) :
    q.1 = 0 ∧ upperTag q.2.toNat := by
  rcases h with c | e
  · exact a.parsed q c
  · exact upper_header (keep := a.keep) (.inr e)

def upperData {sz : Sizes} (a : UpperSet) (raw : UData sz) : UData sz :=
  {raw with cells := finiteCells a.mem (fun q h => (a.header q h).1), chain := a.chain}

variable {V : Type} {sz : Sizes} (Q : QData) (M : MData V)

def recordedCell (q : Query) :=
  (∃ p, ownerBlock p q) ∧ Q.decode q = none ∧ M.decode q = none

theorem recorded_one (q : Query) (h : recordedCell Q M q) : q.1 = 0 := by
  obtain ⟨p,hp⟩ := h.1
  exact hp.1

def recordedData (raw : RData) : RData :=
  { raw with cells := finiteCells (recordedCell Q M) (recorded_one Q M) }

theorem mem_recorded (R : RData) (q : Query) :
    q ∈ (recordedData Q M R).cells ↔ recordedCell Q M q :=
  finiteCells_iff (recordedCell Q M) (recorded_one Q M) q

theorem mem_upper (a : UpperSet) (U : UData sz) (q : Query) :
    q ∈ (upperData a U).cells ↔ a.mem q :=
  finiteCells_iff a.mem (fun q h => (a.header q h).1) q

variable (R : RData) (a : UpperSet) (U : UData sz)

theorem recorded_tag (q : Query) (h : q ∈ (recordedData Q M R).cells) : ownerTag q.2.toNat := by
  obtain ⟨p,hp⟩ := ((mem_recorded Q M R q).mp h).1
  exact owner_tag hp

theorem upper_tag (q : Query) (h : q ∈ (upperData a U).cells) : upperTag q.2.toNat :=
  (a.header q ((mem_upper a U q).mp h)).2

theorem recorded_low (q : Query) (h : q ∈ (recordedData Q M R).cells) :
    q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 ∨ q.2.toNat % 256 = 231 :=
  owner_low (recorded_tag Q M R q h)

theorem upper_low (q : Query) (h : q ∈ (upperData a U).cells) :
    q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 :=
  (upper_tag a U q h).imp And.left And.left

theorem recorded_shape : RecShape (recordedData Q M R) :=
  fun q h => owner_shape (recorded_tag Q M R q h)

theorem upper_shape : UpShape (upperData a U) := by
  intro q h
  have ht := upper_low a U q h
  exact Or.inr (Or.inl (by omega))

theorem no_ring (q : Query) (h : q ∈ (upperData a U).cells) : q.2.toNat % 256 ≠ 231 := by
  have ht := upper_low a U q h
  omega

theorem no_decode (q : Query) (h : q ∈ (recordedData Q M R).cells) :
    Q.decode q = none ∧ M.decode q = none := ((mem_recorded Q M R q).mp h).2

theorem apart (q : Query) (h : q ∈ (recordedData Q M R).cells) : q ∉ (upperData a U).cells := by
  intro hu
  have x := recorded_tag Q M R q h
  have y := upper_tag a U q hu
  unfold ownerTag at x
  unfold upperTag at y
  omega

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
