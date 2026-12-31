import SignLogHeadInstall2752
import SignLogPortFields2752

/-! See docs/reduction/SignLogHeadSeek2752.md. -/
namespace Alias29.U2752.LogHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.PathWindow (slice slice_at slice_run Quiet)
open LowerFrames (choose w pc start count count_le addr base addr_nat cut bias leaf header links
  position origin level seekPC length length_eq low high aligned valid)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

open SignerLog.Scan.PathWindow (Ports portOffers)
variable {s t u : MachineState} {l : Layer}

def Outside (l : Layer) (a : Word) : Prop :=
  a.toNat < base 1 ∨ (base (length l + 1) ≤ a.toNat ∧
    (a.toNat < 0xc0000 ∨ 0x300000 ≤ a.toNat))

theorem Indexed.outside (idx : Indexed l s t) (a : Word) (out : Outside l a) :
    t.getMem a = s.getMem a := by
  obtain ⟨v,h,c⟩ := idx.cleared
  refine (c.other _ ?_).trans (h.outside _ (out.imp id And.left))
  intro i hi
  have away (p : Word) (lo : 0xc0000 ≤ p.toNat) (up : p.toNat ≤ 0x200000) :
      a ≠ LogHeads.slot p i := by
    intro eq
    unfold Outside base at out
    rw [eq,LogHeads.slot,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at out
    omega
  constructor <;> apply away <;> cases l <;> decide +kernel

/-- The initialized words and registers which survive the read-only
part of seek. The control link and tree index stay at 0xb2000/8. -/
structure Ready (l : Layer) (s t : MachineState) : Prop where
  state : t.getReg .x2 = s.getReg .x2
  control : t.getReg .x3 = 0xb2000
  mode : t.getReg .x5 = 0
  root : t.getReg .x6 = 0x92040
  batch : t.getReg .x7 = 0
  packet : t.getReg .x10 = 0x2000
  size : t.getReg .x11 = 64
  output : t.getReg .x12 = 0x2040
  saved : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  last : t.getReg .x28 = addr (length l)
  index : t.getMem 0x2008 = s.getMem 0xb2008
  count : t.getMem 0xb2010 = low (s.getMem 0xb2010) (portOffers l)
  mem : ∀ a, a ≠ 0x2008 → a ≠ 0xb2010 →
    Outside l a → t.getMem a = s.getMem a
  heap : ∃ p, Ports l s p ∧ Indexed l p t

theorem Ready.keep (ready : Ready l s t) (keep : TopSeek.Kept t u) : Ready l s u := by
  obtain ⟨p,ports,heap⟩ := ready.heap
  refine ⟨(keep.regs _ (by decide)).trans ready.state,
    (keep.regs _ (by decide)).trans ready.control,(keep.regs _ (by decide)).trans ready.mode,
    (keep.regs _ (by decide)).trans ready.root,(keep.regs _ (by decide)).trans ready.batch,
    (keep.regs _ (by decide)).trans ready.packet,(keep.regs _ (by decide)).trans ready.size,
    (keep.regs _ (by decide)).trans ready.output,(keep.regs _ (by decide)).trans ready.saved,
    (keep.regs _ (by decide)).trans ready.radix,(keep.regs _ (by decide)).trans ready.last,
    (congrFun keep.mem _).trans ready.index,(congrFun keep.mem _).trans ready.count,
    ?_,p,ports,heap.congr keep.mem⟩
  intro a h1 h2 ha
  exact (congrFun keep.mem _).trans (ready.mem a h1 h2 ha)

theorem prepare (port : Ports l s t) (exit : Exit l t u) : Ready l s u := by
  refine ⟨(exit.kept _ (by decide)).trans (port.kept _ (by decide)),
    (exit.kept _ (by decide)).trans port.control,(exit.kept _ (by decide)).trans port.mode,
    exit.start,exit.batch,(exit.kept _ (by decide)).trans port.packet,
    (exit.kept _ (by decide)).trans port.size,(exit.kept _ (by decide)).trans port.output,
    exit.saved,exit.radix,exit.last,?_,?_,?_,t,port,exit.heap⟩
  · exact (exit.heap.outside _ (.inl (by decide))).trans port.index
  · exact (exit.heap.outside _ (.inr (by cases l <;> decide))).trans port.count
  · intro a h1 h2 ha
    exact (exit.heap.outside a ha).trans (port.mem a h1 h2)

theorem Ready.read (ready : Ready l s t) (j : Nat) (lo : 1 ≤ j) (hi : j < LowerFrames.count l) :
    Fields l j t := by
  obtain ⟨_,_,heap⟩ := ready.heap
  exact heap.read j lo hi

end Alias29.U2752.LogHeap
