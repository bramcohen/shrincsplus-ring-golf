import EvaluatedHashStep

/-! Transfer of successful exits across finite prefixes. See SignLogActualCover2752. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

def ExitLink (im : Image) (h : Hash) (s t : MachineState) (b : ℕ) : Prop :=
  ∃ j ≤ b, ∀ fuel, (evalWithAnswerFn h (Riscv.execute im (fuel+j) s)).exit =
    (evalWithAnswerFn h (Riscv.execute im fuel t)).exit

def Succeeds (im : Image) (h : Hash) (s : MachineState) (b : ℕ) : Prop :=
  ∀ fuel, b ≤ fuel → (evalWithAnswerFn h (Riscv.execute im fuel s)).exit = .success

variable {im : Image} {h : Hash} {s t u : MachineState} {a b c : ℕ}

theorem ExitLink.refl : ExitLink im h s s 0 := ⟨0,le_rfl,fun _ => rfl⟩

theorem ExitLink.weaken (e : ExitLink im h s t a) (le : a ≤ b) : ExitLink im h s t b := by
  obtain ⟨j,hj,run⟩ := e
  exact ⟨j,hj.trans le,run⟩

theorem ExitLink.trans (e : ExitLink im h s t a) (f : ExitLink im h t u b) :
    ExitLink im h s u (a+b) := by
  obtain ⟨i,hi,ei⟩ := e
  obtain ⟨j,hj,ej⟩ := f
  refine ⟨i+j,Nat.add_le_add hi hj,fun fuel => ?_⟩
  rw [show fuel + (i+j) = fuel + j + i by omega,ei,ej]

theorem ExitLink.steps (run : Steps im s a c t) : ExitLink im h s t a := by
  refine ⟨a,le_rfl,fun fuel => ?_⟩
  rw [run.execute,evalWithAnswerFn_map]
  rfl

theorem ExitLink.hash (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) :
    ExitLink im h s (writeHash s (h (hashInput s))) 1 := by
  refine ⟨1,le_rfl,fun fuel => ?_⟩
  rw [evaluated_hash_step h fuel op mode valid]
  rfl

theorem ExitLink.success (e : ExitLink im h s t a) (tail : Succeeds im h t b)
    (le : a + b ≤ c) : Succeeds im h s c := by
  obtain ⟨j,hj,run⟩ := e
  intro fuel hf
  rw [show fuel = fuel - j + j by omega,run]
  exact tail _ (by omega)

#print axioms ExitLink.refl
#print axioms ExitLink.weaken
#print axioms ExitLink.trans
#print axioms ExitLink.steps
#print axioms ExitLink.hash
#print axioms ExitLink.success
end Alias29.U2752.SignerLog.Scan
