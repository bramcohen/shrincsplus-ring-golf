import SignOwnerProgress
import SignOwnerLastVisit

/-! Statement and proofs; built by the lead before landing.

The last nonroot owner batch is a checkpoint of the first pass: it takes at most the capacity of
its output in blocks, keeps the protected frame, the offer counter and the caller link, and ends at a
ready batch state, which the second pass scans. The checkpoint holds for every invariant and rank. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores.OwnerOffer
open Attached hiding count
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {s : MachineState} {q : Hash} {h : Tree} {budget rank : Nat}
    {g : HT3.Loop.Layout} {parent modulus r : Nat}
    {I : MachineState → Nat → Nat → Prop}

theorem last_checkpoint (w : Batch.Last h g parent modulus r s) (fits : g.cap ≤ budget) :
    ∃ work, work ≤ budget ∧ Piece image q
      (fun t => ∃ left, work + left ≤ budget ∧ Checkpoint q h I s t left rank) s work := by
  obtain ⟨u,_,blocks,_,pre,out,_,ready⟩ := Batch.ready w q
  have flow := Transfer.of_last w out
  obtain ⟨c,start⟩ := pre.piece (post := Eq u) rfl
  have run : Piece image q (Eq u) s g.cap := ⟨c,start.weaken out.count le_rfl⟩
  refine ⟨g.cap,fits,run.bind (c := 0) ?_⟩
  rintro _ rfl
  exact ⟨0,.next ⟨budget - g.cap,by omega,.scan flow ready⟩⟩

#print axioms last_checkpoint
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
