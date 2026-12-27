import SignIssuedReadback

/-! The honest experiment on the actual issued path. Acceptance
depends on the public key returned by this run of key generation. -/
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

variable {z : Verifier.Reference.Decoded h m}

namespace Readback

theorem compression (r : Readback sk m mark f h z v n c b) :
    (evalWithAnswerFn h (images2752.run .sign (sk,m))).compressions ≤ b := r.bound.2

theorem finish (r : Readback sk m mark f h z v n c b)
    (room : n ≤ CYCLE_LIMIT ∨ c < CYCLE_LIMIT) :
    let out := evalWithAnswerFn h (images2752.run .sign (sk,m))
    out.output = some z.encode ∧ out.cycles = c ∧ out.compressions = b := by
  rcases r.result with ⟨sig,cycles,blocks,_⟩|⟨_,_,high,late⟩
  · exact ⟨sig,cycles,blocks⟩
  · have bound := high.trans r.bound.1
    omega

theorem honest (r : Readback sk m mark f h z v n c b) :
    (evalWithAnswerFn h (images2752.honest sk m)).success = true ↔
      (images2752.exec h .sign (sk,m)).exit ≠ .unfinished ∧
      ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk ∧
        candidate h z.digest z.fields pk = some pk := by
  rw [images2752.honest_success_iff h sk m]
  constructor
  · rintro ⟨pk,sig,key,sign,yes⟩
    rcases r.result with ⟨out,_,_,run⟩|⟨out,_⟩
    · have eq := Option.some.inj (sign.symm.trans out)
      subst sig
      refine ⟨by rw [run]; change Exit.success ≠ Exit.unfinished; decide,pk,key,(r.check pk).1.mp ?_⟩
      cases hres : (evalWithAnswerFn h (images2752.run .verify (m,pk,z.encode))).output with
      | none => rw [hres] at yes; contradiction
      | some u => cases u; rfl
    · rw [out] at sign
      contradiction
  · rintro ⟨done,pk,key,same⟩
    rcases r.result with ⟨out,_,_,_⟩|⟨_,wait,_⟩
    · refine ⟨pk,z.encode,key,out,?_⟩
      rw [(r.check pk).1.mpr same]
      rfl
    · exact (done wait).elim

#print axioms compression
#print axioms finish
#print axioms honest
end Readback
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
