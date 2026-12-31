import R9aSearchInduction2752

/-! See R9aTraversal2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.SignRows (Stages AddressStages)
open Scan.TargetStages (S visit model launch ownerStart Covers C R)
variable {sk : SecretKey} {m : Message} {h : Hash} {p : Place}
  {sa : Salt} {a : BitVec 256} {retained : Place → Bool} {mark : Mark}

open ShrincsGolf.Riscv
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)
open Uniform2752.GiveUp.Phys (ReplayFacts)
variable {word : ℕ → BitVec 256} {salt : ℕ → Salt} {active : ℕ → Prop}

open Alias29.Images.FieldTree (Node)
open Scan.TargetStages.Retry.A5 (Traversal)
open Scan.TargetStages.Retry.A5.Live (pairedSeeksAcross)

theorem traversal : Traversal := by
  intro x u w ready
  exact pairedSeeksAcross ready

variable {pair : Node × Node} {tree : MachineState}

theorem pickedPresence
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree)
    (sa sb : Salt) {b : BitVec 256} (l : pick mark a = some p) (r : pick mark b = some p)
    (first : ((S sk m sa a).r0 h p).2.isSome = true) :
    ((S sk m sb b).r0 h p).2.isSome = true :=
  traversal.presence root boot sa sb l r first

theorem retainedIndexed
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree)
    (live : ∀ v, retained v = true → ∃ t, Witness sk m mark h v t)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) (active : ℕ → Prop) :
    Indexed sk m mark h retained word salt active :=
  traversal.indexed root boot live word salt active

def planOfRetained
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree)
    (live : ∀ v, retained v = true → ∃ t, Witness sk m mark h v t)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) : Plan :=
  planOfIndexed (retainedIndexed root boot live word salt (fun _ => True))

theorem planOfRetained_failed
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree)
    (live : ∀ v, retained v = true → ∃ t, Witness sk m mark h v t)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) (i : ℕ) (f : Stage) :
    (planOfRetained root boot live word salt).failed i f ↔
      ∃ p, pick mark (word i) = some p ∧
        evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inl f := Iff.rfl

#print axioms planOfRetained

#print axioms traversal
#print axioms pickedPresence
#print axioms retainedIndexed
#print axioms planOfRetained_failed
end Alias29.U2752.SignerLog.Reader.Replay
end
