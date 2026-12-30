import SignLogCapChildAfter2752
import SignLogCapChildTipHeld2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.PathWindow.OwnerPair (found exhausted_range)
open TopSeek (loc Span current limit label stateAddr incWord)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {l : Tree} {s t u : MachineState} {n : Nat}

variable {P : Word → Prop} {entry : MachineState} {w : Word} {i : Nat}

theorem RowWrite.fixed (row : RowWrite s t w) (lo : 0x101000 ≤ (s.getReg .x4).toNat)
    (hi : (s.getReg .x4).toNat < 0x103000) : Fixed s t := by
  intro z hz
  apply row.keep
  intro eq
  have off : (24 : Word).toNat = 24 := rfl
  unfold fixedAddr at hz
  rw [eq,stateAddr,BitVec.toNat_add_of_lt (by omega)] at hz
  omega

theorem RowWrite.stable (row : RowWrite s t w) (lo : 0x101000 ≤ (s.getReg .x4).toNat)
    (hi : (s.getReg .x4).toNat < 0x103000) (fr : Frozen entry s) :
    Frozen entry t ∧ ControlMemory s t := by
  have keep (z : Word) (hz : z.toNat ≤ 0x100010 ∨ 0x104000 ≤ z.toNat) : t.getMem z = s.getMem z := by
    apply row.keep
    intro eq
    have off : (24 : Word).toNat = 24 := rfl
    rw [eq,stateAddr,BitVec.toNat_add_of_lt (by omega)] at hz
    omega
  exact ⟨fun z hz => (keep z (by omega)).trans (fr z hz),
    fun z hz => keep z (by rcases hz with h|h|h|h|rfl|rfl <;> first | decide | omega)⟩

theorem RowStart.hitHeld (r : RowStart l s) (h : Hash)
    (no : Bypassed s n) (p : Available s n)
    (eq : label s (current s) = label s (TopSeek.slot s n))
    (lo : 0x101000 ≤ (s.getReg .x4).toNat) (hi : (s.getReg .x4).toNat < 0x103000)
    (pool : Pool P) (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK h entry s)
    (draw : Held P s i (current s)) (peer : Held P s i (TopSeek.slot s n)) :
    ∃ t, Prefix image h ownerStop s t (4*n+22) ∧ t.pc = loc l.seek 90 ∧
      RowWrite s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((TopSeek.slot s n+32).truncate 32)) ∧
      ChildReady t ∧ Frozen entry t ∧ CacheOK h entry t ∧ ControlMemory s t ∧
      Held P t i (t.getReg .x17) ∧ Held P t i (t.getReg .x18) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then TopSeek.slot s n else current s) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then current s else TopSeek.slot s n) := by
  obtain ⟨t,path,pc,row,left,right⟩ := r.hit h no p eq
  have keep := (row.fixed lo hi).framePool pool
  obtain ⟨ft,ctrl⟩ := row.stable lo hi fr
  have d := frameHeld keep draw
  have e := frameHeld keep peer
  refine ⟨t,path,pc,row,row.ready ready lo (by omega),ft,(frameSilent keep).cache cache,
    ctrl,?_,?_,left,right⟩
  · rw [left]; split <;> assumption
  · rw [right]; split <;> assumption

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
