import SignWinningEmit2752
import SignEmittedVerifier2752

/-! A run from the start of the prefix to a winning offer and its
issued bytes. The verifier sees the digest and fields of that offer. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Uniform2752
open Uniform2752.Digest (Place Mark)
open RingRows (Run)
open Attached.Route (SameSalt)
open Verifier.Reference (candidate)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s u t root old d entry : MachineState} {p : Place} {a : BitVec 256}
  {h : Tree} {q : Hash} {k b n j : Nat} {m : Message} {mark : Mark}
  {history : Loop.History Place}

/-- The count includes the final callback. The prefix has its own
cost and fuel, while the last offer through HALT costs at most 97,339. -/
def Issued (f : Attached.Route.Records p a old d u) (q : Hash) (m : Message)
    (mark : Mark) (s : MachineState) (blocks : Nat) : Prop :=
  ∃ sig v c, f.Emitted q sig v c ∧ c ≤ 97339 ∧
    (∃ steps cost, ∀ fuel, evalWithAnswerFn q (Riscv.execute image (fuel+97339+steps) s) =
      ⟨.success,v,cost+c,blocks⟩) ∧
    ∃ z : Verifier.Reference.Decoded q m, z.encode = readBuffer v 80 2752 ∧ z.digest.val = a ∧
      (Uniform2752.Digest.layout z.digest).1.1 = p ∧
      (Uniform2752.Digest.layout z.digest).2 = mark (Uniform2752.Digest.layout z.digest).1 ∧
      Wire.fields z.fields = f.emittedFields q ∧
      ∀ pk : PublicKey,
        let r := evalWithAnswerFn q (images2752.run .verify (m,pk,readBuffer v 80 2752))
        (r.output = some () ↔ candidate q z.digest z.fields pk = some pk) ∧
        (r.output = none ↔ candidate q z.digest z.fields pk ≠ some pk) ∧
        (r.output = some () → r.compressions = 2257)

theorem Winner.issue (w : Winner h q root u t k)
    (caller : h.link = (Attached.Route.height p).link)
    (f : Attached.Route.Records p a old d u) (header : PathWire.Header u)
    (pre : Run q s u b) (same : SameSalt d u)
    (hit : AttachedEntry entry q old d n j a p)
    (loaded : Loop.Loaded entry m) (hn : n < 2^25)
    (answer : q (SaltWire.index entry q (2^25 - (n+1))) = a)
    (pick : Digest.select mark history a = some p)
    (ok : PackInputs f) : Issued f q m mark s (b+1) := by
  obtain ⟨sig,v,c,out⟩ := w.emitted caller f header ok
  obtain ⟨z,data,reply,pos,token,fields⟩ := out.typed hit same.1 same.2 loaded hn answer pick
  refine ⟨sig,v,c,out,out.uniform.1,run_to_output pre out,z,data,reply,pos,token,fields,fun pk => ?_⟩
  have r := z.result pk
  rw [data] at r
  exact r

#print axioms Winner.issue
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
