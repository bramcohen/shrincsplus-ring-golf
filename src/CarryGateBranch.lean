import CarryGateConstants

/-! Unsigned cutoff and carry test. The 1-cycle path goes straight to
the rejection PC. Otherwise REMU writes the carry, and BNE rejects any
mismatch with the entire requested word, including invalid requests. -/

namespace Alias29.U2752.CarryGate.Ports
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

variable (r : Ports) {im : Image} {s : MachineState}

def next (s : MachineState) := s.setPC (s.pc + 4)
def rem (s : MachineState) := rv64_remu (s.getReg r.q) (s.getReg r.count)
def write (s : MachineState) := execInstrBr (next s) (.REMU r.carry r.q r.count)
def finish (s : MachineState) :=
  if (s.getReg r.q).toNat < (s.getReg r.limit).toNat then
    (r.write s).setPC (s.pc + if r.rem s = s.getReg r.want then 12 else 16)
  else s.setPC (s.pc + 16)

structure TestCode (im : Image) (s : MachineState) : Prop where
  cut : fetch im s = some (.base (.BGEU r.q r.limit 16))
  rem : fetch im (next s) = some (.base (.REMU r.carry r.q r.count))
  cmp : fetch im (r.write s) = some (.base (.BNE r.carry r.want 8))

private theorem cmpStep (s : MachineState) :
    ordinaryStep (r.write s) (.base (.BNE r.carry r.want 8)) =
      some ((r.write s).setPC (s.pc + if r.rem s = s.getReg r.want then 12 else 16)) := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨_, _, _, ⟨wc, _⟩, ⟨_, _, cz⟩, _⟩ := nd
  have want : (r.write s).getReg r.want = s.getReg r.want := by
    simp only [write, next, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm wc)]
  have carry : (r.write s).getReg r.carry = r.rem s := by
    simp only [write, next, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq cz]
    rfl
  change some (execInstrBr (r.write s) (.BNE r.carry r.want 8)) = _
  rw [execInstrBr, carry, want]
  by_cases h : r.rem s = s.getReg r.want
  · rw [if_neg (by simp [h]), if_pos h]
    change some ((r.write s).setPC (s.pc + 4 + 4 + 4)) = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [if_pos (by simp [h]), if_neg h]
    change some ((r.write s).setPC (s.pc + 4 + 4 + 8)) = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem test (code : r.TestCode im s) :
    let u := r.finish s
    let below := (s.getReg r.q).toNat < (s.getReg r.limit).toNat
    Steps im s (if below then 3 else 1) (if below then 6 else 1) u ∧
    u.pc = s.pc + (if below ∧ r.rem s = s.getReg r.want then 12 else 16) ∧
    u.getReg r.carry = (if below then r.rem s else s.getReg r.carry) ∧
    (∀ p, u.getMem p = s.getMem p) ∧ ∀ i, i ≠ r.carry → u.getReg i = s.getReg i := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨_, _, _, _, ⟨_, _, cz⟩, _⟩ := nd
  by_cases h : (s.getReg r.q).toNat < (s.getReg r.limit).toNat
  · simp only [finish, h, if_true, true_and]
    refine ⟨.step code.cut ?_ (.step code.rem rfl (.step code.cmp (r.cmpStep s) (.refl _))),
      rfl, ?_, ?_, ?_⟩
    · change some (execInstrBr s (.BGEU r.q r.limit 16)) = _
      rw [execInstrBr, BitVec.ult_eq_decide, if_neg (by simp [h])]
      rfl
    · simp only [write, next, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq cz]
      rfl
    · intro p
      simp only [write, next, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    · intro i hi
      simp only [write, next, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi)]
  · simp only [finish, h, if_false, false_and]
    refine ⟨.step code.cut ?_ (.refl _), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
    change some (execInstrBr s (.BGEU r.q r.limit 16)) = _
    rw [execInstrBr, BitVec.ult_eq_decide, if_pos (by simp [h])]
    rfl

#print axioms test
end Alias29.U2752.CarryGate.Ports
