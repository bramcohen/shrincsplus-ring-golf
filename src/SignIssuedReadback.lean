import SignIssuedFuel

/-! Read the actual 2,752-byte output, or identify a fuel cutoff
before this issued signature. Both cases carry the charged cost. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Uniform2752
open Uniform2752.Digest (Place Mark)
open Verifier.Reference (candidate)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s u t v old d entry : MachineState} {p : Place} {a : BitVec 256}
  {h : Hash} {k b n j c : Nat} {m : Message} {mark : Mark} {sk : SecretKey}
  {f : Attached.Route.Records p a old d u}

structure Readback (sk : SecretKey) (m : Message) (mark : Mark)
    (f : Attached.Route.Records p a old d u) (h : Hash)
    (z : Verifier.Reference.Decoded h m) (v : MachineState) (steps cost blocks : Nat) : Prop where
  emitted : ∃ sig fee, f.Emitted h sig v fee ∧ fee ≤ 97339
  bytes : z.encode = readBuffer v 80 2752
  digest : z.digest.val = a
  place : (Uniform2752.Digest.layout z.digest).1.1 = p
  token : (Uniform2752.Digest.layout z.digest).2 = mark (Uniform2752.Digest.layout z.digest).1
  fields : Wire.fields z.fields = f.emittedFields h
  check : ∀ pk : PublicKey,
    let r := evalWithAnswerFn h (legacy2752.run .verify (m,pk,z.encode))
    (r.output = some () ↔ candidate h z.digest z.fields pk = some pk) ∧
    (r.output = none ↔ candidate h z.digest z.fields pk ≠ some pk) ∧
    (r.output = some () → r.compressions = 2257)
  bound : let r := evalWithAnswerFn h (legacy2752.run .sign (sk,m))
    r.cycles ≤ cost ∧ r.compressions ≤ blocks
  result : let r := evalWithAnswerFn h (legacy2752.run .sign (sk,m))
    let e := legacy2752.exec h .sign (sk,m)
    (r.output = some z.encode ∧ r.cycles = cost ∧ r.compressions = blocks ∧
      e = ⟨.success,v,cost,blocks⟩) ∨
    (r.output = none ∧ e.exit = .unfinished ∧ CYCLE_LIMIT ≤ r.cycles ∧ CYCLE_LIMIT < steps)

theorem Issued.readback
    (issued : Issued f h m mark (initialState legacy2752 .sign (sk,m)) b) :
    ∃ z v steps cost, Readback sk m mark f h z v steps cost b := by
  obtain ⟨sig,v,c,emitted,lim,⟨n,cost,run⟩,z,bytes,digest,pos,token,fields,check⟩ := issued
  obtain ⟨cycles,blocks,out⟩ := issued_fuel run CYCLE_LIMIT
  refine ⟨z,v,97339+n,cost+c,⟨sig,c,emitted,lim⟩,bytes,digest,pos,token,fields,?_,?_,?_⟩
  · intro pk
    rw [bytes]
    exact check pk
  · dsimp only
    rw [legacy2752.run_cycles h .sign (sk,m),legacy2752.run_compressions h .sign (sk,m)]
    exact ⟨cycles,blocks⟩
  · dsimp only
    rw [legacy2752.run_output_eq h .sign (sk,m),legacy2752.run_cycles h .sign (sk,m),legacy2752.run_compressions h .sign (sk,m)]
    change (legacy2752.exec h .sign (sk,m) = ⟨.success,v,cost+c,b⟩ ∨
      (legacy2752.exec h .sign (sk,m)).exit = .unfinished ∧
      CYCLE_LIMIT ≤ (legacy2752.exec h .sign (sk,m)).cycles ∧ CYCLE_LIMIT < 97339+n) at out
    unfold Submission.exec at out ⊢
    rcases out with done|⟨wait,high,late⟩
    · left
      rw [done, bytes]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · right
      refine ⟨?_,wait,high,late⟩
      dsimp only
      rw [wait]
      rfl

#print axioms Issued.readback
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
