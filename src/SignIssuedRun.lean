import SignIssuedHonest

/-! Include a charged signing prefix and recover the observed
call counts when the honest experiment succeeds. -/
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

theorem Readback.accepted (r : Readback sk m mark f h z v n c b)
    (ok : (evalWithAnswerFn h (legacy2752.honest sk m)).success = true) :
    let sign := evalWithAnswerFn h (legacy2752.run .sign (sk,m))
    sign.output = some z.encode ∧ sign.cycles = c ∧ sign.compressions = b ∧
    ∃ pk, (evalWithAnswerFn h (legacy2752.run .keygen sk)).output = some pk ∧
      candidate h z.digest z.fields pk = some pk ∧
      let verify := evalWithAnswerFn h (legacy2752.run .verify (m,pk,z.encode))
      verify.output = some () ∧ verify.compressions = 2257 := by
  obtain ⟨done,pk,key,matchKey⟩ := r.honest.mp ok
  rcases r.result with ⟨out,cycles,blocks,_⟩|⟨_,wait,_⟩
  · have pass := (r.check pk).1.mpr matchKey
    exact ⟨out,cycles,blocks,pk,key,matchKey,pass,(r.check pk).2.2 pass⟩
  · exact (done wait).elim

/-- On this path any under-limit observed charge suffices to exclude
cutoff. There is no need to know the length of the prefix. -/
theorem Readback.under (r : Readback sk m mark f h z v n c b)
    (small : (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).cycles < CYCLE_LIMIT) :
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).output = some z.encode ∧
    ((evalWithAnswerFn h (legacy2752.honest sk m)).success = true ↔
      ∃ pk, (evalWithAnswerFn h (legacy2752.run .keygen sk)).output = some pk ∧
        candidate h z.digest z.fields pk = some pk) := by
  rcases r.result with ⟨out,_,_,finished⟩|⟨_,_,high,_⟩
  · have stop : (legacy2752.exec h .sign (sk,m)).exit ≠ .unfinished := by
      rw [finished]
      change Exit.success ≠ Exit.unfinished
      decide
    exact ⟨out,r.honest.trans (and_iff_right stop)⟩
  · exact (small.not_ge high).elim

theorem Issued.from_entry (issued : Issued f h m mark s b)
    (pre : LeafMark.Runs .sign h (initialState legacy2752 .sign (sk,m)) s k c j) :
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤ j+b ∧
      ∃ z v steps cost, Readback sk m mark f h z v steps cost (j+b) := by
  obtain ⟨z,v,n,total,read⟩ := (issued.prefix pre).readback
  exact ⟨read.compression,z,v,n,total,read⟩

#print axioms Readback.accepted
#print axioms Readback.under
#print axioms Issued.from_entry
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
