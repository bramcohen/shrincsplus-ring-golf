import SignLogCapChildCharges2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}

structure Extended (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (D : Nat → Prop) (j : Nat) (s t : MachineState) (c b : Nat → Nat) : Prop where
  run : Running h g entry lists v D t b
  pc : t.pc = TopSeek.loc l.seek 18
  ptr : t.getReg .x4 = framePtr j
  progress : Progress h j s t c b
  added : b j = c j+1

def Request (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) (j : Nat) :=
  ∀ {D s c}, Demand D j → Running h g entry lists v D s c →
    s.pc = l.seek → s.getReg .x4 = framePtr j → c j < (lists j).length →
    ∃ t b r, Prefix SignerLog.image g ownerStop s t r ∧
      Extended l h g entry lists v D j s t c b ∧ spent h s c + r + 100 ≤ spent h t b

theorem cursorBounds (ix : i < 128) :
    0x101000 ≤ (framePtr i+24).toNat ∧ (framePtr i+24).toNat < 0x103000 := by
  have p := Lazy.frame_nat ix
  have off : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem Inputs.leafRequest (a : Inputs h g entry lists v) (l : OwnerOffer.Tree)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) : Request l h g entry lists v j := by
  intro D s c w run pc ptr live
  have lo : 4 ≤ j := le_trans (by cases h <;> decide : 4 ≤ h.count) leaf
  have low : 2 ≤ j := by omega
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have cap := a.listsOK.cap j low hi
  have room := lt_of_lt_of_le live cap
  obtain ⟨t,k,cost,path,next,ready,node,mode,root,x3,clear,cache,fr,ctrl,frames,writes⟩ :=
    run.frames.seekTip leaf hi pc ptr run.root run.mode run.ready run.clear run.cache
      run.frozen a.choices a.depth a.table a.degree (a.listsOK.nodup j low hi) live cap
      (a.listsOK.atIndex low hi) (a.listsOK.request run.frames leaf hi run.frozen live)
  have range := (childLayout h).range low room
  have pos : (Signer.OwnerTip.w ((childLayout h).slot j (c j))).toNat =
      (childLayout h).slot j (c j) := by
    rw [Signer.OwnerTip.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have keep (i : Nat) (ix : i < 128) (ne : i ≠ j) :
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24) := by
    have span := cursorBounds ix
    exact writes _ (by omega) (by rw [ptr]; exact (cursorApart ix small ne).1) (.inl (by omega))
  have mem (i : Nat) (_ : 2 ≤ i) (lt : i < h.count) (ne : i ≠ j) :=
    keep i (by omega) ne
  have wait := (run.paused.hide j).complete w mem (fun lt => False.elim (by omega))
  have heap := HeapKeep.append lo small ptr room pos writes
  have prog := Progress.complete (j := j) ctrl x3 heap (fun i lt => keep i (by omega) (by omega))
  refine ⟨t,bump c j,k,path,⟨⟨frames,wait,ready,fr,cache,root,mode,clear⟩,next,node,prog,
    by simp [bump]⟩,?_⟩
  rw [spent_tip leaf hi mem]
  omega

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
