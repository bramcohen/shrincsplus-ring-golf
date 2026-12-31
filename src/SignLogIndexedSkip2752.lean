import SignLogExitLink2752
import SignLogCapRestore2752
import SignLogSkip2752

/-! See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open SignerLog.Scan (ExitLink)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open Alias29.U2752.Signer.Scan (Frame Advanced restored Outside)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s t entry tree : MachineState} {i j : ℕ} {fs : History Place}
    {h : Hash} {mark : Mark} {a : BitVec 256}

theorem ScanAt.again_exact (d : ScanAt entry tree h mark fs i j s)
    (ix : t.getReg .x25 = BitVec.ofNat 64 (i+1))
    (frame : Frame s (t.setReg .x25 (s.getReg .x25))) :
    Active (i+1) j → ScanAt entry tree h mark fs (i+1) j (t.setPC (guardPC (i+1) j)) := by
  intro live
  rw [guardPC,if_pos live]
  have keep (x : Word) (hx : x.toNat < 4096 ∨ 4192 ≤ x.toNat) :
      (t.setPC 0x1238).getMem x = s.getMem x := by
    apply frame.mem
    refine ⟨?_,?_,hx.imp_left (fun _ => by omega)⟩ <;> rintro rfl <;> exact absurd hx (by decide)
  have data : Carry entry tree h mark (t.setPC 0x1238) :=
    d.carry.transfer (fun x hx => keep x hx.away)
  have hd := frame.header d.header
  have aim := frame.ready d.target
  refine ⟨live,Nat.le.step d.order,rfl,
    ⟨hd.first,hd.m0,hd.m1,hd.m2,hd.m3,hd.pad⟩,
    (frame.regs .x8 (by decide)).trans d.lo,(frame.regs .x9 (by decide)).trans d.hi,
    ix,(frame.regs .x26 (by decide)).trans d.bound,?_,d.length,?_,
    ⟨aim.state,aim.lut,aim.period,aim.radix,aim.stride,aim.offset,aim.first,aim.second,
      data.table,data.tokens⟩,data⟩
  · rw [keep _ (by decide)]
    exact d.paid
  · exact d.both.frame fun x hx => keep x (.inr (by have := history_band hx; omega))

theorem ScanAt.direct_exact (d : ScanAt entry tree h mark fs i j s) (f : Frame s t) :
    Active (i+1) j → ScanAt entry tree h mark fs (i+1) j
      ((t.setReg .x25 (BitVec.ofNat 64 (i+1))).setPC (guardPC (i+1) j)) := by
  refine d.again_exact (t := t.setReg .x25 (BitVec.ofNat 64 (i+1))) rfl ?_
  refine ⟨?_,f.mem⟩
  intro r hr
  by_cases e : r = .x25
  · subst r; rfl
  · refine Eq.trans ?_ (f.regs r hr)
    cases r <;> first | rfl | exact absurd rfl e

theorem ScanAt.marked_exact (d : ScanAt entry tree h mark fs i j s) (adv : Advanced s t i a) :
    Active (i+1) j → ScanAt entry tree h mark fs (i+1) j ((restored t).setPC (guardPC (i+1) j)) := by
  refine d.again_exact (t := restored t) adv.counter ?_
  refine ⟨?_,adv.outside⟩
  intro r hr
  cases r <;> first | rfl | exact d.target.stride.symm | exact d.target.offset.symm |
    exact d.target.first.symm | (refine Eq.trans ?_ (adv.keep _ ?_); rfl; decide) |
    exact absurd hr (by decide)

#print axioms ScanAt.again_exact
#print axioms ScanAt.direct_exact
#print axioms ScanAt.marked_exact
end Alias29.U2752.LogCap
