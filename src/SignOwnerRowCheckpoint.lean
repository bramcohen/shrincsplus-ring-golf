import SignOwnerLazyWalk
import SignOwnerOfferLoop

/-! Statement and proofs; built by the lead before landing.

A pending lazy row, with its frame open and its cursor saved, restarts in a finite number of
ordinary steps. The restart ends at an actual lazy result whose cost is within the row bound, and it
keeps the protected frame, the offer counter and the caller link. It is a segment of no HASH block. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

theorem restart_piece {entry : MachineState} {mark : Mark} {q : Hash} {hh : Stores.Owner.Height} {s : MachineState}
    {j n k : Nat} (b : Stores.Owner.Lazy.Row s j n k) (pc : s.pc = hh.seek)
    (ptr : s.getReg .x4 = Stores.Owner.framePtr j) (room : Stores.Owner.Lazy.openAt s j)
    (saved : TopSeek.word s (Stores.Owner.framePtr j) 28 = Stores.Owner.Lazy.partner s j n k) :
    ∃ u c, Stores.Owner.Lazy.Result hh s u j n k c ∧
      c ≤ 4 * (Stores.Owner.Lazy.count n - k) + 5 ∧ Transfer s u ∧ Piece image q (Eq u) s 0 := by
  obtain ⟨u,c,run,res⟩ := b.restart pc ptr room saved
  have wf := res.change.frame
    (by first | (have := b.high; omega) | (have := b.toParent.high; omega))
    (supported entry mark).bounds
  exact ⟨u,c,res,res.cost,⟨wf.base,wf.ctrl,wf.link,wf.credits,wf.frame⟩,⟨_,.steps run (.next rfl)⟩⟩

#print axioms restart_piece
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
