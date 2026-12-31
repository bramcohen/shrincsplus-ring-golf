import VerifierDivideFirst
import VerifierRing2752
import Wire2752Sig
import VerifierCombine2752
namespace Alias29.U2752.Verifier.Descriptors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
def pathBase (k : Fin 4) := paths + 1152*k.val
def dispatchCode := (unpack.drop 84).take 8
theorem dispatch_at : CodeAt image 6192 dispatchCode :=
 CodeAt.sub CopyHigh.unpack_at 84 8 (by decide +kernel)
shrincs_block selectRow := symRun {} dispatchCode 6192 8
structure Selected (s t : MachineState) (k : Fin 4) : Prop where
 pc : t.pc = 6224
 descriptor : t.getReg .x12 = Combine.slot (pathBase k) 0
 out : t.getReg .x13 = Combine.slot 0x5000 0
 limit : t.getReg .x14 = Combine.slot 0x5000 36
 regs : RegsPreserved [.x5,.x6,.x12,.x13,.x14] s t
 mem : ∀ p, t.getMem p = s.getMem p
variable {s t : MachineState} {k : Fin 4}
theorem dispatch (pc : s.pc = 6192)
  (ptr : s.getReg .x12 = Combine.slot descriptors 143)
  (profile : s.getMem 4392 = BitVec.ofNat 64 k.val) :
  ∃ t, Steps image s 8 11 t ∧ Selected s t k := by
 have run := symRun_sound selectRow dispatch_at s pc trivial
 refine ⟨_, run, rfl, ?_, rfl, rfl,
  SymState.regsPreserved (st := selectRow.res.st) (by decide) s _,
  SymState.memEq_of_nil (st := selectRow.res.st) rfl s _⟩
 change s.getReg .x12 + s.getMem 4392 * 1152 = _
 rw [ptr, profile]
 fin_cases k <;> rfl
theorem Selected.active (d : Selected s t k) {m x : Nat} (a : FirstDivide.Active s m x) :
  FirstDivide.Active t m x := by
 have same : DivideLoop.WEq t s := by
  intro p _
  rw [MachineState.getWord32, MachineState.getWord32, d.mem]
 exact ⟨a.bound, (d.regs _ (by decide)).trans a.low, (d.regs _ (by decide)).trans a.high,
  FirstDivide.zero_eq same a.above, (FirstDivide.value_eq same
   (Nat.succ_le_succ a.bound)).trans a.amount⟩
#print axioms dispatch
#print axioms Selected.active
end Alias29.U2752.Verifier.Descriptors
