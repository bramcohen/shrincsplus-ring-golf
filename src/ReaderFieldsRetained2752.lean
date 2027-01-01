import ReaderFieldsBuffer2752
import ReaderFieldsSources2752
import ReaderFieldsRender2752
import SignLogRetainedHead2752

/-! Assemble all 180 fields on one retained visit. See R9aFields2752. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (observed)
open PathWire.Selected (Tail witness render numeric)
open Stores.OwnerOffer (query)
open Verifier.Descriptors (profileIndex)
open Attached.Route.HeadTrail (nonces labels)
open Uniform2752.CountScreen (newCT)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Fields same_bytes)
open CapIssue.Writer (from_offer returned)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {x : Paid} {d w u z a b s t i T : MachineState} {y : ℕ}

def Retained.reads (r : Retained x d w z s i) : OwnerFinish.Reads :=
  OwnerFinish.collect
    (OwnerCodec.tip x.rowIndex (observed (profileIndex r.a) x.rowIndex s) s)
    s (x.h (query s)) (CapIssue.salt x.entry x.h x.n).val
    (fun l => (nonces r.pr l).toNat) (Top.quotient x.across)
    (fun l => labels r.pr l / newCT l.val)

def Retained.payload (r : Retained x d w z s i) :=
  render (profileIndex r.a) r.reads.array r.o

theorem KeptHead.assemble {r : Retained x d w z s i} (kept : KeptHead r)
    (f : Front x d w y u z a b) (l : Launch x d w) (k : Held a b s t)
    (p : RootWordsAt x.roots x.old) :
    ∃ v : Wire.Sig2752 (profileIndex r.a), r.payload = some (Wire.pack v) ∧
      ∀ path, Tail (profileIndex r.a) x.rowIndex (observed (profileIndex r.a) x.rowIndex s)
        i path → Fields v (r.offer.ok.head.attach path) := by
  obtain ⟨_,_,_,salt,_⟩ := witness r.offer
  have eq := OwnerFinish.collect_eq r.offer.ok salt kept.nonce (r.quotient f l k p) kept.quotient
  obtain ⟨v,out,fields⟩ := numeric r.offer.ok eq (profileIndex r.a) r.o
  refine ⟨v,out,?_⟩
  intro path tail
  rw [r.unique path tail]
  exact fields

theorem KeptHead.buffer {r : Retained x d w z s i} (kept : KeptHead r)
    (f : Front x d w y u z a b) (l : Launch x d w) (k : Held a b s t)
    (p : RootWordsAt x.roots x.old)
    (run : CapIssue.Arrived x.entry x.h T) (halt : Issued.Halt SignerLog.History.im T)
    (atI : CapIssue.Arrived x.entry x.h i) : r.payload = returned T := by
  obtain ⟨v,out,fields⟩ := kept.assemble f l k p
  obtain ⟨path,tail,_,packed,_⟩ := from_offer run halt atI r.offer
  rw [out,same_bytes (fields path tail),returned,packed]

#print axioms KeptHead.assemble
#print axioms KeptHead.buffer
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
