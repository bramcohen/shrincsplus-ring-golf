import VerificationLeafCode

/-! Keep the first answer in words 2 to 5 across the three stores.
The first block may contain nonzero data in the last two words. -/

namespace Alias29.U2752.LeafDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 4000

variable {s : MachineState} {p : Packet} {base : Word} {a : Answer}

theorem edit_mem (src : s.getReg .x10 = 4096#64) (w : Word) :
    (edited s base).getMem w =
      if w = 4152#64 then 0 else if w = 4144#64 then 0 else
      if w = 4096#64 then ((s.getMem 4096 <<< (24 : Nat)) >>> (24 : Nat)) + 1024#64 + 1024#64
      else s.getMem w := by
  simp only [edited, SymState.toState_getMem, fixup.res, memEval, Addr.eval, E.eval, src]
  rw [BitVec.add_assoc]
  rfl

theorem edit_frame (src : s.getReg .x10 = 4096#64) : Frame s (edited s base) := by
  refine ⟨SymState.regsPreserved (st := fixup.res.st) (by decide) s _, ?_⟩
  intro w hw
  rw [edit_mem src]
  have far (v : Word) (lo : 4096 ≤ v.toNat) (hi : v.toNat < 4160) : w ≠ v := by
    rintro rfl
    omega
  rw [if_neg (far _ (by decide) (by decide)), if_neg (far _ (by decide) (by decide)),
    if_neg (far _ (by decide) (by decide))]

structure Saved (p : Packet) (a : Answer) (s : MachineState) : Prop where
  ports : Ports s
  head : s.getMem 4096 = p.input 0
  tree : s.getMem 4104 = p.tree
  reply : Reply s a

theorem Saved.block (h : Saved p a s) : Block (edited s base) (p.again a) := by
  obtain ⟨r,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  intro j hj
  rw [edit_mem r.src]
  interval_cases j
  · exact (congrArg (fun x : Word => ((x <<< (24 : Nat)) >>> (24 : Nat)) + 1024#64 + 1024#64)
      h₀).trans (p.header a)
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · rfl
  · rfl

def after (s : MachineState) (base : Word) (p : Packet) (a : Answer) :=
  branched (writeHash s a) base p.layer

theorem keep (r : Ports s) (a : Answer) (p : Packet) : Frame s (after s base p a) :=
  (r.frame a).trans ⟨branch_regs _ _ _, fun w _ => branch_mem _ _ _ w⟩

theorem saved (r : Ports s) (b : Block s p.input) (a : Answer) :
    Saved p a (after s base p a) := by
  refine ⟨r.after (keep r a p), ?_, ?_, ?_⟩
  · rw [after, branch_mem, r.other _ _ (by decide)]
    exact b 0 (by decide)
  · rw [after, branch_mem, r.other _ _ (by decide)]
    exact b 1 (by decide)
  · simp only [after, Reply, branch_mem]
    exact r.reply a

#print axioms Saved.block
#print axioms saved
#print axioms edit_frame
end Alias29.U2752.LeafDispatch

-- rss41002
