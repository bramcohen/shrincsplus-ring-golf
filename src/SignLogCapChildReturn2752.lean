import SignLogCapChildMemory2752
import SignLogCapChildRow2752
import SignLogCapChildReady2752
import SignLogCapChildOutput2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Interface at the next seek". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {l : Tree} {s t u : MachineState} {q : Hash} {n m : Nat} {a : BitVec 256}

theorem tipSite (l : Tree) : Signer.OwnerMenu.Site (loc l.seek 65) := by
  unfold Signer.OwnerMenu.Site; cases l <;> decide

theorem tipReturn {f base : Nat} (r : Signer.OwnerMenu.Result q s u t (loc l.seek 65) f base n)
    (e : Signer.OwnerMenu.Entry s (loc l.seek 65) f base n)
    (ready : ChildReady s) (mode : s.getReg .x7 = 0) :
    t.pc = loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 := by
  have mem := tipControls r e
  have small := mem 4320 (by unfold controlAddr; decide)
  have ctrl : t.getMem 0x100008 = s.getMem 0x100008 := by
    have lo := e.frame_lo
    have start := e.list_lo
    have k : (0x100008 : Word).toNat = 0x100008 := rfl
    apply r.frame _ (e.outside _ (by decide)) (by omega) (by omega)
    intro i eq
    have h := (Signer.OwnerTip.search_found eq).1
    omega
  refine ⟨?_,⟨r.ports.state,r.divisor.trans ready.radix,r.ports.mode,r.ports.src,r.ports.len,
    r.ports.dst,r.position.trans small.symm,ctrl.trans (ready.ctrl.trans small.symm)⟩,
    r.saved _ (by decide),(r.saved _ (by decide)).trans mode,r.saved _ (by decide),r.saved _ (by decide)⟩
  rw [r.pc,Signer.OwnerTip.dispatch,if_pos mode]
  cases l <;> rfl

theorem readyStep (ready : ChildReady s)
    (regs : RegsPreserved (.x1 :: TopSeek.scratch) s t)
    (same : ∀ z : Word, z.toNat ≤ 0x100008 → t.getMem z = s.getMem z) : ChildReady t :=
  ⟨(regs _ (by decide)).trans ready.stack,(regs _ (by decide)).trans ready.radix,
    (regs _ (by decide)).trans ready.hash,(regs _ (by decide)).trans ready.src,
    (regs _ (by decide)).trans ready.len,(regs _ (by decide)).trans ready.dst,
    (same _ (by decide)).trans (ready.packet.trans (same _ (by decide)).symm),
    (same _ (by decide)).trans (ready.ctrl.trans (same _ (by decide)).symm)⟩

theorem RowWrite.ready {w : Word} (row : RowWrite s t w) (ready : ChildReady s)
    (lo : 0x101000 ≤ (s.getReg .x4).toNat) (hi : (s.getReg .x4).toNat < 0x104000) :
    ChildReady t := by
  apply readyStep ready row.regs
  intro z hz
  apply row.keep
  intro eq
  rw [eq,TopSeek.stateAddr,BitVec.toNat_add_of_lt (by change _ + 24 < _; omega)] at hz
  change _ + 24 ≤ _ at hz
  omega

theorem joinReturn (out : OwnerMatched.Inserted l.seek 90 s u a n m) (agree : Agree u t)
    (ready : ChildReady s) (mode : s.getReg .x7 = 0)
    (same : ∀ z : Word, z.toNat ≤ 0x100008 → z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat →
      t.getMem z = s.getMem z) :
    t.pc = loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 := by
  have small := same 4320 (by decide) (by decide)
  have ctrl := same 0x100008 (by decide) (by decide)
  have pos := (agree.getMem 0x2008).trans out.receipt.tree
  have regs (r : Reg) (h1 : r ≠ .x1) (h9 : r ≠ .x9) (hr : r ∉ HT3.Matched.changed) :
      t.getReg r = s.getReg r := (agree.regs r h1 h9).trans (out.regs r hr)
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_,pos.trans (ready.packet.trans small.symm),
    ctrl.trans (ready.ctrl.trans small.symm)⟩,?_,?_,?_,?_⟩
  · rw [agree.pc,out.pc,OwnerMatched.destination,if_pos mode]
  all_goals rw [regs _ (by decide) (by decide) (by decide)]
  exacts [ready.stack,ready.radix,ready.hash,ready.src,ready.len,ready.dst,mode]

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
