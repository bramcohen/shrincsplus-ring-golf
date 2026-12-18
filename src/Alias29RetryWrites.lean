import Alias29RetryBits
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 120000

theorem rowWrite (s : MachineState) (r : Fin 412) (hp : s.pc=5088#64)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 r.val) :
    Steps Sign.image s 10 10 (st248 s) ∧ (st248 s).pc = 5180#64 ∧
      (st248 s).mem = set s.mem 393216 (BitVec.ofNat 64 r.val) := by
  have h := valid 393216 r.val (by decide) (by decide) (by omega)
  have ho : b248.res.obligs s := by
    simp only [Result.obligs,b248.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h24]
    exact h
  refine ⟨run248 s hp ho,rfl,?_⟩
  rw [←h24]
  rfl
theorem slotWrite (s : MachineState) (r : Fin 412) (y : Fin 512) (hp : s.pc=5136#64)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 r.val) (h25 : s.getReg .x25 = BitVec.ofNat 64 y.val) :
    Steps Sign.image s 11 11 (st260 s) ∧ (st260 s).pc = 5180#64 ∧
      (st260 s).mem = set s.mem 397312 (BitVec.ofNat 64 (512*r.val+y.val)) := by
  have h := valid 397312 (512*r.val+y.val) (by decide) (by decide) (by omega)
  rw [← pairEq,←h24,←h25] at h
  have ho : b260.res.obligs s := by
    simp only [Result.obligs,b260.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    exact h
  refine ⟨run260 s hp ho,rfl,?_⟩
  rw [←pairEq,←h24,←h25]
  rfl
#print axioms rowWrite
#print axioms slotWrite
end Alias29.Images.Retry
