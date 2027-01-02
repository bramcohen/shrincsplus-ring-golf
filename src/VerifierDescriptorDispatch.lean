import VerifierDivide2752
import VerifierCombine2752

/-! After the 143rd fixed descriptor the verifier selects a row of
36 path descriptors using the profile saved by the digest selector. -/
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

abbrev selectRow.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x1128#64))
  let e1 : E := (.bin .mul e0 (.c 0x480#64))
  ⟨⟨{ RegFile.init with r5 := e1, r6 := (.c 0x480#64), r12 := (.bin .add (.reg .x12) e1), r13 := (.c 0x5000#64), r14 := (.c 0x5480#64) }, [], []⟩, (.c 0x1850#64), .fuel, 8, 11⟩
theorem selectRow : (symRun {} dispatchCode 6192 8) = some selectRow.res := by rfl

/-- The last fixed descriptor leaves x12 pointing to the start of
the path table. The chosen row has its own output cursor and limit. -/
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

/-- The active quotient span survives the row selection. -/
theorem Selected.active (d : Selected s t k) {m x : Nat} (a : FirstDivide.Active s m x) :
    FirstDivide.Active t m x := by
  have same : DivideLoop.WEq t s := by
    intro p _
    rw [MachineState.getWord32, MachineState.getWord32, d.mem]
  exact ⟨a.bound, (d.regs _ (by decide)).trans a.low, (d.regs _ (by decide)).trans a.high,
    FirstDivide.zero_eq same a.above, (FirstDivide.value_eq same
      (Nat.succ_le_succ a.bound)).trans a.amount⟩

/-- The fixed loop has advanced the descriptor pointer 143 times.
Include the final combine and fall-through in the dispatch charge. -/
theorem last_fixed (pc : s.pc = 6076)
    (ptr : s.getReg .x12 = Combine.slot descriptors 142)
    (width : Combine.width s = Combine.fixedWidth 142)
    (out : s.getReg .x13 = Combine.slot 0x2000 142)
    (limit : s.getReg .x14 = Combine.slot 0x2000 143)
    (profile : s.getMem 4392 = BitVec.ofNat 64 k.val) :
    ∃ u t, Steps image s 26 29 t ∧ Combine.Done s u ∧ Selected (u.setPC 6192) t k := by
  obtain ⟨u, write, d, edge⟩ := Combine.fixed_run ⟨142,by decide⟩ pc width out limit
  have endPtr : u.getReg .x12 = Combine.slot descriptors 143 := by rw [d.descriptor, ptr]; rfl
  have saved : u.getMem 4392 = BitVec.ofNat 64 k.val :=
    (d.frame _ (by rw [out]; decide)).trans profile
  obtain ⟨t,r,sel⟩ := dispatch (s := u.setPC 6192) rfl endPtr saved
  exact ⟨u, t, (write.trans edge).trans r, d, sel⟩

#print axioms dispatch
#print axioms last_fixed
#print axioms Selected.active
end Alias29.U2752.Verifier.Descriptors
