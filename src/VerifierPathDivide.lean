import VerifierDivideSpan
import VerifierCombine2752
namespace Alias29.U2752.Verifier.PathDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstDivide
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
variable {s t : MachineState} {m d x : Nat}
theorem divide_at : CodeAt image 6224 divide :=
 CodeAt.sub CopyHigh.unpack_at 92 17 (by decide +kernel)
theorem run (pc : s.pc = 6224) (a : Active s m x) (hd : 0 < d) (bound : d ≤ 2^28)
  (valid : accessValid (s.getReg .x12) 8 = true)
  (read : s.getMem (s.getReg .x12) = BitVec.ofNat 64 d) :
  ∃ t, Steps image s (instructions m (x/d)) (cycles m (x/d)) t ∧ Divided s t m d x 6292 :=
 runAt divide_at pc a hd bound valid read
theorem test (pc : s.pc = 6480) :
  Steps image s 1 1 (s.setPC (if s.getReg .x26 = 0 then 6496 else 6484)) := by
 have code : CodeAt image 6480 [branch 0 26 0 4] :=
  CodeAt.sub CopyHigh.unpack_at 156 1 (by decide +kernel)
 have ins : fetch image s = some (.base (.BEQ .x26 .x0 16)) :=
  (code.fetch _ pc).trans rfl
 refine .step ins ?_ (.refl _)
 rw [classify_sound (m := .branch .eq .x26 .x0 16) rfl, Micro.exec, CmpOp.eval, pc]
 simp only [show s.getReg .x0 = 0 from rfl, beq_iff_eq]
 rfl
theorem ring_at : CodeAt image 6496 ring := by
 apply CodeAt.of_append (pre := entry ++ position ++ ringDigits ++ unpack)
  (post := owner ++ layers ++ top ++ compareKey)
 · simp only [image, code, List.append_assoc]
 · decide +kernel
 · decide +kernel
shrincs_block deny := symRun {} reject 6484 3
structure Rejected (s t : MachineState) : Prop where
 steps : Steps image s 3 3 t
 pc : t.pc = 6492
 halt : fetch image t = some (.base .ECALL)
 mode : t.getReg .x5 = 1
 status : t.getReg .x10 = 1
 regs : RegsPreserved [.x5,.x10] s t
 mem : ∀ p, t.getMem p = s.getMem p
theorem stop (pc : s.pc = 6480) (nonzero : s.getReg .x26 ≠ 0) :
  ∃ t, Rejected s t := by
 have head := test pc
 rw [if_neg nonzero] at head
 have code : CodeAt image 6484 reject := CodeAt.sub CopyHigh.unpack_at 157 3 (by decide +kernel)
 let u := s.setPC 6484
 have tail := symRun_sound deny code u rfl trivial
 exact ⟨_, head.trans tail, rfl, symRun_ecall deny code u trivial rfl,
  rfl, rfl, SymState.regsPreserved (st := deny.res.st) (by decide) u _,
  SymState.memEq_of_nil (st := deny.res.st) rfl u _⟩
theorem Rejected.execute (r : Rejected s t) (fuel : Nat) :
  Riscv.execute image (fuel + 4) s = pure ⟨.failure, t, 4, 0⟩ := by
 rw [show fuel + 4 = fuel + 1 + 3 from rfl, r.steps.execute,
  execute_halt fuel r.halt r.mode, r.status, map_pure]
 rfl
#print axioms run
#print axioms test
#print axioms ring_at
#print axioms stop
#print axioms Rejected.execute
end Alias29.U2752.Verifier.PathDivide
