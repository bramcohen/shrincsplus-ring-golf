import Alias29ColumnCalls
namespace Alias29.Images.KeyFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 500000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

def first (s : MachineState) := seed (save s)
theorem firstRun (s : MachineState) (p : s.pc = 7480#64) (sp : s.getReg .x2 = 16776336#64)
    (h : s.getReg .x13 = 412#64) (z : s.getReg .x12 = 0) (v : s.getReg .x14 = 23552#64) :
    (∃ c, Steps Keygen.image s 40 c (first s)) ∧ Ready 0 (first s) := by
  have o : b_save.res.obligs s := by
    simp only [Result.obligs,b_save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,sp]
    decide
  have hs := run_save _ p o
  have pc : (save s).pc = 7532#64 := by
    simp only [save,Result.toState_pc,b_save.res,E.eval,BinOp.eval,CmpOp.eval,z,h]
    decide
  have a : (save s).getReg .x14 = 23552#64 := v
  have o' : b_seed.res.obligs (save s) := by
    simp only [Result.obligs,b_seed.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,a]
    decide
  have ht := run_seed _ pc o'
  exact ⟨⟨_,hs.trans ht⟩,rfl,fetch_seed _ o',rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms firstRun
end Alias29.Images.KeyFloor
