import VerificationLeafCode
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
#print axioms edit_frame
end Alias29.U2752.LeafDispatch
