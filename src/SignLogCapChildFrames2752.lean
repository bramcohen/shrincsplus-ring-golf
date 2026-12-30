import SignLogCapChildStatic2752
import SignLogCapChildFilledDeep2752
import SignLogCapChildFilledTip2752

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

def remaining (h : Height) (j : Nat) := h.value.toNat - j.log2

structure Frames (h : Height) (s : MachineState) (c : Nat → Nat)
    (v : Nat → Nat → RowLabel) : Prop where
  placed : Placed (childLayout h) h s c
  fields : Static h s
  filled : (childLayout h).Filled c (remaining h) (parentMod h) v s

variable {h : Height} {s t : MachineState} {j : Nat} {v : Nat → Nat → RowLabel}
  {c : Nat → Nat} {p : Word}

theorem Ready.frames (a : Ready h s t) (pc : s.pc = h.entry)
    (run : Steps SignerLog.image s (h.cost+390) (h.cost+390) t) :
    Frames h t (fun _ => 0) v :=
  ⟨a.placed,a.staticData pc run,fun _ _ _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

theorem Frames.cursor (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    Frames h t c v := by
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  refine ⟨a.placed.cursor lo hi mem,a.fields.move small (fun z _ _ _ ne => mem z ne),
    a.filled.fixed ?_⟩
  intro z hz
  apply mem
  intro eq
  have addr := Lazy.frame_nat small
  have off : (24 : Word).toNat = 24 := rfl
  unfold Alias29.U2752.LogHeads.Bucket.Site.fixedAddr at hz
  rw [eq,BitVec.toNat_add_of_lt (by omega)] at hz
  omega

theorem Frames.append (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (room : c j < (childLayout h).cap j) (ptr : s.getReg .x4 = framePtr j)
    (valid : OwnerOffer.Entry p) (write : ExtensionMemory s t p)
    (start : TopSeek.first t (framePtr j) = TopSeek.first s (framePtr j))
    (last : endAt t j = endAt s j + 32)
    (next : (childLayout h).Filled (bump c j) (remaining h) (parentMod h) v t) :
    Frames h t (bump c j) v := by
  have size := (Heap.width h).2
  refine ⟨a.placed.appendSlot lo hi room ptr valid write start last,
    a.fields.move (j := j) (by omega) ?_,next⟩
  intro z low high ne _
  exact write.frames valid _ (by omega) (by omega) (by rw [ptr]; exact ne)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
