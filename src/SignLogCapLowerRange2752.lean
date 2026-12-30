import SignLogCapLowerChoose2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.TopSeek.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u : MachineState} {l : Layer} {w : Word}

structure Prepared (s t : MachineState) : Prop where
  mem : t.mem = s.mem
  regs : RegsPreserved (.x1 :: scratch) s t
  frame : t.getReg .x4 = s.getReg .x4
  step : t.getReg .x13 = s.getReg .x13
  side : t.getReg .x14 = s.getReg .x14
  cursor : t.getReg .x16 = s.getReg .x16
  draw : t.getReg .x20 = current s
  key : t.getReg .x21 = label s (current s)
  stop : t.getReg .x22 = limit s

theorem prepare (pc : s.pc = loc (LowerFrames.seekPC l) 24) (mode : s.getReg .x7 = 0)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64)
    (valid : Span (current s) 32) (deep : s.getReg .x4 ≠ s.getReg .x6) :
    ∃ t, Steps SignerLog.image s 13 13 t ∧
      t.pc = loc (LowerFrames.seekPC l) 39 ∧ Prepared s t := by
  let a := out (LowerFrames.seekPC l) 24 starts.res s
  have run : Steps SignerLog.image s 9 9 a :=
    (window l).segment starts rfl (by decide) (by intro z; cases z <;> rfl) pc (by
      simp only [Result.obligs,starts.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      exact ⟨p.1,p.load 0 (by decide) (by decide),d.1,d.load 0 (by decide) (by decide)⟩)
  have ap : a.pc = loc (LowerFrames.seekPC l) (if s.getReg .x7 == 0 then 38 else 33) :=
    branch 0x1038 0x1024 rfl (by decide) (by decide)
  rw [if_pos (beq_iff_eq.mpr mode)] at ap
  have keep : Kept s a := kept rfl rfl
  have draw : a.getReg .x20 = current s := rfl
  obtain ⟨t,last,here,mem,regs,key⟩ := load_tag ap (draw.symm ▸ valid) deep
  refine ⟨t,run.trans last,here,⟨mem.trans keep.mem,?_,regs .x4 (by decide),
    regs .x13 (by decide),regs .x14 (by decide),regs .x16 (by decide),
    regs .x20 (by decide),?_,regs .x22 (by decide)⟩⟩
  · intro z hz
    have ok : z ∉ [.x1,.x21] := by cases z <;> first | exact absurd hz (by decide) | decide
    exact (regs z ok).trans (keep.regs z (fun h => hz (List.mem_cons_of_mem _ h)))
  · rw [key,draw,label,word,MachineState.getMem,keep.mem]
    rfl

structure Changed (s t : MachineState) (w : Word) : Prop where
  regs : RegsPreserved (.x1 :: scratch) s t
  frame : t.getReg .x4 = s.getReg .x4
  stored : t.getMem (stateAddr s) = w
  keep : ∀ a, a ≠ stateAddr s → t.getMem a = s.getMem a

theorem Prepared.change (a : Prepared s t) (b : Write t u w) : Changed s u w := by
  have addr : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  refine ⟨fun z hz => (b.regs z (fun h => hz (List.mem_cons_of_mem _ h))).trans
    (a.regs z hz),b.frame.trans a.frame,addr ▸ b.stored,?_⟩
  exact fun x hx => (b.keep x (fun eq => hx (eq.trans addr))).trans (congrFun a.mem x)

#print axioms prepare
#print axioms Prepared.change
end Alias29.U2752.TopSeek.Deep
