import R9aTraversal2752
import SignLogA5Actual2752
import SignLogA5FirstReturn2752

/-! See R9aPlaceResult2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.Images.FieldTree (Node)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.SignRows (Stages)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)
open Scan.TargetStages (S visit)

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : Node × Node}
    {mark : Mark} {a : BitVec 256} {p : Place} {retained : Place → Bool}

private theorem samePresence {x y : Option Unit}
    (forward : x.isSome = true → y.isSome = true)
    (backward : y.isSome = true → x.isSome = true) : x = y := by
  cases x <;> cases y
  · rfl
  · exact Bool.noConfusion (backward rfl)
  · exact Bool.noConfusion (forward rfl)
  · rfl

theorem pickedVisitEq
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (sa sb : Salt) {b : BitVec 256}
    (l : pick mark a = some p) (r : pick mark b = some p) :
    evalWithAnswerFn h (visit sk m sa a p) =
      evalWithAnswerFn h (visit sk m sb b p) := by
  obtain ⟨tree,boot⟩ := (LogCap.BootProof.topAgreement sk m h pair root).returned
  have eq : ((S sk m sa a).r0 h p).2 = ((S sk m sb b).r0 h p).2 :=
    samePresence (pickedPresence root boot sa sb l r) (pickedPresence root boot sb sa r l)
  simp only [Scan.TargetStages.compose,Stages.compose_eval]
  unfold Stages.outcome
  rw [eq] <;> rfl

def successful (sk : SecretKey) (m : Message) (mark : Mark) (h : Hash) (p : Place) : Bool :=
  decide (∃ t, Witness sk m mark h p t)

theorem successfulWitness : successful sk m mark h p = true ↔ ∃ t, Witness sk m mark h p t :=
  decide_eq_true_iff

theorem successful_iff
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (sa : Salt) (l : pick mark a = some p) :
    successful sk m mark h p = true ↔
      evalWithAnswerFn h (visit sk m sa a p) = Sum.inr () := by
  rw [successfulWitness]
  constructor
  · rintro ⟨t,hit,win⟩
    exact (pickedVisitEq (m := m) root sa t.1 l hit).trans win
  · exact fun win => ⟨(sa,a),l,win⟩

theorem retainedOfSuccess
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (subset : ∀ v, retained v = true → successful sk m mark h v = true)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) (active : ℕ → Prop) :
    Indexed sk m mark h retained word salt active := by
  obtain ⟨tree,boot⟩ := (LogCap.BootProof.topAgreement sk m h pair root).returned
  exact retainedIndexed root boot (fun v hv => successfulWitness.mp (subset v hv))
    word salt active

def maximalPlan (m : Message) (mark : Mark)
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) : Plan :=
  planOfIndexed (retainedOfSuccess (m := m) (mark := mark)
    (retained := successful sk m mark h) root (fun _ h₁ => h₁) word salt (fun _ => True))

theorem maximalPlan_failed (m : Message) (mark : Mark)
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) (i : ℕ) (f : Stage) :
    (maximalPlan m mark root word salt).failed i f ↔ ∃ v, pick mark (word i) = some v ∧
      evalWithAnswerFn h (visit sk m (salt i) (word i) v) = Sum.inl f := Iff.rfl

theorem noSharedWin {sa : Salt} {f : Stage} {v : Place}
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (hit : pick mark a = some p)
    (failed : evalWithAnswerFn h (visit sk m sa a p) = Sum.inl f)
    (shared : addrEq f v p) : successful sk m mark h v = false := by
  let plan := maximalPlan m mark root (fun _ => a) (fun _ => sa)
  have bad : plan.failed 0 f := ⟨p,hit,failed⟩
  exact plan.excludes 0 p f hit bad v shared

#print axioms successful
#print axioms maximalPlan

#print axioms samePresence
#print axioms pickedVisitEq
#print axioms successfulWitness
#print axioms successful_iff
#print axioms retainedOfSuccess
#print axioms maximalPlan_failed
#print axioms noSharedWin
end Alias29.U2752.SignerLog.Reader.Replay
end
