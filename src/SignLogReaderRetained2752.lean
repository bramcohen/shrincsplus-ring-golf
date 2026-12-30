import SignLogReaderReplay2752

/-! Named physical input. See SignLogReaderJoint2752, named physical input.
The option and the retained predicate are fixed on the whole prefix. -/
namespace Alias29.U2752.SignerLog.Reader.CapReplay
open ShrincsGolf OracleComp OracleSpec RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2752.Digest (Mark Place pick)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys
open Uniform2752.SignRows (Stages)
open Uniform2752.PhysSelect (addrEq)
open Uniform2754.Calls.Digest (Stage)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000

variable {O Out : Type} (S : Salt → BitVec 256 → Stages O Out)
  (visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out))
  (mark : Mark) (m : Message) (base : Salt) (h : Hash)
  (i : Nat) (p : Place) (keep : Place → Bool)

structure Retained : Prop where
  active : keep p = true
  live : ∀ q, keep q = true → ∃ sa a out, (S sa a).outcome h q = .inr out
  picked : ∀ u < i, ∀ q, pick mark (raw m base h u) = some q →
    keep q = true → ∃ out, result visit m base h u q = .inr out

variable {S visit mark m base h i p keep} {D : Finset Query} {st : MachineState}
  {C : Set D} {R : Nat → Place → Set D} {fs : History Place} {j : Nat} {out : Out}

theorem Retained.off (a : Retained S visit mark m base h i p keep)
    (rf : ReplayFacts st visit S C R) (win : Success mark visit m base h out i j fs p) :
    ∀ f ∈ fs, ∀ q, addrEq f.2 q f.1 → keep q = false :=
  win.pre.offAt rf keep a.live a.picked

#print axioms Retained.off
end
end Alias29.U2752.SignerLog.Reader.CapReplay
