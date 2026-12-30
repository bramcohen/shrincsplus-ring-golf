import SignLogRingWalk2752

/-! Transport short row fragments. Only the next 40 instructions
beyond the row exit are needed. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def window : Direct.Windows := [(0x6a8c,195)]
def reach (p : Word) : Direct.Windows := [(0x6a8c,157+(p.toNat-0x6cf8)/4)]
def test (p : Word) (i : Instruction) := Direct.checked (reach p) p i

theorem verified : window.all (Direct.valid test) := by decide +kernel

variable {s t : MachineState} {i : Instruction} {n c : ℕ} {h : Hash}

theorem next_pc (here : Direct.inside window s.pc)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch image s = some i ∧ Direct.inside (reach s.pc) t.pc := by
  obtain ⟨same,check⟩ := Direct.fetched verified here op
  refine ⟨same,?_⟩
  unfold test Direct.checked at check
  split at check
  next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
  next =>
    cases typ : classify i with
    | none => simp [typ] at check
    | some m =>
      rw [typ] at check
      rw [classify_sound typ] at step
      exact Direct.move (m := m) check step

private theorem by_word (h : Hash) (run : Steps Signer.image s n c t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat / 4 + n ≤ 0x6d98 / 4) (limit : n ≤ 40) :
    Steps image s n c t ∧ Prefix image h ownerStop s t n := by
  induction run with
  | refl => exact ⟨.refl _,Prefix.refl⟩
  | @step s u t i k d op step tail ih =>
    have here : Direct.inside window s.pc := by
      simp only [Direct.inside,window,List.any_cons,List.any_nil,Bool.or_false,decide_eq_true_eq]
      omega
    obtain ⟨same,go⟩ := next_pc here op step
    simp only [Direct.inside,reach,List.any_cons,List.any_nil,Bool.or_false,decide_eq_true_eq] at go
    obtain ⟨rest,pre⟩ := ih go.1 (by omega) (by omega)
    have avoid : ¬ ownerStop s := by
      rintro (e|e) <;> rw [e] at here <;> exact absurd here (by decide)
    refine ⟨.step same step rest,?_⟩
    rw [Nat.add_comm k 1]
    exact (Prefix.ordinary avoid same step).trans pre

theorem short_run (h : Hash) (run : Steps Signer.image s n c t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat + 4*n ≤ 0x6d98) (limit : n ≤ 40) :
    Steps image s n c t ∧ Prefix image h ownerStop s t n := by
  exact by_word h run low (by omega) limit

#print axioms verified
#print axioms next_pc
#print axioms by_word
#print axioms short_run
end Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow
