import ReaderFieldsTicket2752
import ReaderFieldsJoint2752

/-! R9aFields2752, preparation choice. Certificates are erased from the panel. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (Prior)
open Attached (lower)
open Attached.Route (HeadTrail)
open Signer.PackValue (triple)
open Verifier.Descriptors (profileIndex)
open Uniform2752.Digest (Place)
open Uniform2754.Compiler.Tape.ReaderService (TicketRow)
open TicketRow (Key Table)
open CapIssue.Writer (returned)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def SavedLink (row : TicketRow) (h : Hash) (s : MachineState) : Prop :=
  ∃ (p q : Place) (e d t : MachineState) (pr : Prior p e t) (qr : Prior q d s)
    (g : Hash) (start : MachineState) (qs rs : List Query),
    HeadTrail pr ∧ HeadTrail qr ∧
    (∀ l, callbackPairAt l (pr.first (lower l)) (qr.first (lower l))) ∧
    LowRun g row.profile start t qs ∧ LowRun h row.profile start s rs ∧
    (∀ a ∈ qs, a ∈ rs → g a = h a) ∧
    ∀ i hi, row.saved i hi = (triple t.mem i).toNat

theorem SavedLink.read {row : TicketRow} {h : Hash} {s : MachineState}
    (link : SavedLink row h s) (i : ℕ) (hi : OwnerFinish.Reads.savedSlot i) :
    row.saved i hi = (triple s.mem i).toNat := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,left,right,pairs,a,b,common,stored⟩ := link
  rw [stored i hi,saved_pair left right pairs a b common i hi]

def Visit (rows : Table) (q : Key) (T : MachineState) : Prop :=
  ∃ (row : TicketRow) (x : Paid) (d w u z a b s t i : MachineState)
    (y : ℕ) (r : Retained x d w z s i),
    rows q = some row ∧ KeptHead r ∧ Front x d w y u z a b ∧ Launch x d w ∧
    Held a b s t ∧ RootWordsAt x.roots x.old ∧
    CapIssue.Arrived x.entry x.h T ∧ Issued.Halt SignerLog.History.im T ∧
    CapIssue.Arrived x.entry x.h i ∧
    row.Sources q (profileIndex r.a) r.reads r.o ∧ SavedLink row x.h s

variable {rows : Table} {q : Key} {T U : MachineState}

theorem Visit.result (v : Visit rows q T) :
    (rows q).bind (fun r => r.pack q) = returned T := by
  obtain ⟨row,x,d,w,u,z,a,b,s,t,i,y,r,hit,kept,f,l,k,p,run,halt,atI,src,link⟩ := v
  rw [hit]
  change row.pack q = _
  exact src.result link.read (kept.buffer f l k p run halt atI)

theorem Visit.same (a : Visit rows q T) (b : Visit rows q U) :
    returned T = returned U := a.result.symm.trans b.result

#print axioms SavedLink.read
#print axioms Visit.result
#print axioms Visit.same
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
