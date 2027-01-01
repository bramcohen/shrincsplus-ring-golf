import SignLogA5Descend2752

/-! See SignLogA5Induction2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}

theorem scanCopy (f : Deep.Outcome h s u j n k result) (bound : j < 128) : KeptCopy s u :=
  ⟨(f.stable bound).quiet.low,fun z _ hi => f.change.outside bound z (by omega)⟩

theorem scanControl (a : Control x s) (f : Deep.Outcome h s u j n k result) (bound : j < 128) :
    Control x u :=
  ⟨(f.change.regs .x3 (by decide)).trans a.ctrl,
    (f.change.outside bound _ (by decide)).trans a.link⟩

theorem BothFor.scan {D : MenuRelation} [MenuMoves D] (w : BothFor D x A c L s t) (lo : 1 < j) (hi : j < h.count)
    (f : Deep.Outcome h s u j n k result) (g : Deep.Outcome h t v j n k result) :
    BothFor D x A c L u v := by
  have := width h
  have bound : j < 128 := by omega
  have a := scanUpdate bound f.change
  have b := scanUpdate bound g.change
  refine ⟨w.origins.same w.ok.book.left (fun z hz => f.change.outside bound z (by omega)) (scanCopy f bound),
    ⟨w.ok.book.scan lo.le hi f g,
    w.ok.fit.transport w.ok.book.left (fun z hz => f.change.outside bound z (by omega))⟩,
    ⟨w.ctx.desc.move (Transfer.scan bound f.change) (Transfer.scan bound g.change),
      MenuMoves.move w.ctx.data (scanCopy f bound) (scanCopy g bound)⟩,
    w.dir.scan w.ok.book.left bound f.change g.change,headUpdate w.heads a,
    f.active w.left lo.le hi,g.active w.right lo.le hi,w.space.update a,w.other.update b,
    scanControl w.ctrl f bound,scanControl w.ctrl' g bound,?_,?_⟩
  · have left : u.getReg .x26 = s.getReg .x26 := f.change.regs .x26 (by decide)
    have right : v.getReg .x26 = t.getReg .x26 := g.change.regs .x26 (by decide)
    exact right.trans (w.twins.trans left.symm)
  · rw [(f.stable bound).quiet.number]; exact w.more

theorem scanRoom (a : Update s u j 0) (room : endAt s j < limitAt s j) :
    endAt u j < limitAt u j := by
  have eq : limitAt u j = limitAt s j := congrArg BitVec.toNat (a.field a.bound 8 (.inl rfl))
  simpa [eq,a.finish] using room

structure MatchCutFor (D : MenuRelation) (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j n k r : ℕ) : Prop where
  both : BothFor D x A c L s t
  deep : 1 < j
  hi : j < h.count
  room : endAt s j < limitAt s j
  draw : Drawn c j n
  spine : Spine h c s t j
  rest : Resting h A c s t j
  rows : ∃ b d, MatchedRow h A c b s j n k r ∧ MatchedRow h A c d t j n k r

structure ScanningFor (D : MenuRelation) (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j n k B : ℕ) : Prop where
  both : BothFor D x A c L s t
  deep : 1 < j
  hi : j < h.count
  room : endAt s j < limitAt s j
  draw : Drawn c j n
  spine : Spine h c s t j
  rest : Resting h A c s t j
  left : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k
  right : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row t j n k
  balance : Reserve.ScanBalance A c L s j n k B

abbrev MatchCut (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h)) := MatchCutFor MenuData x A c L
abbrev Scanning (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h)) := ScanningFor MenuData x A c L

#print axioms scanCopy
#print axioms scanControl
#print axioms BothFor.scan
#print axioms scanRoom
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
