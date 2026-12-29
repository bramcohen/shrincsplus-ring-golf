import SignLogRingCharge2752
import SignStoreOwnerClear

/-! Transport the setup, turns and jump of the menu clear. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.MenuWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open RowWindow (Charge)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def window : Direct.Windows := [(0x6d8c,6)]
def reach (p : Word) : Direct.Windows := [(0x6d8c,2+(p.toNat-0x6d8c)/4)]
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
    (low : 0x6d8c ≤ s.pc.toNat) (high : s.pc.toNat / 4 + n ≤ 0x6da4 / 4) (limit : n ≤ 3) :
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
    (low : 0x6d8c ≤ s.pc.toNat) (high : s.pc.toNat + 4*n ≤ 0x6da4) (limit : n ≤ 3) :
    Steps image s n c t ∧ Prefix image h ownerStop s t n := by
  exact by_word h run low (by omega) limit

theorem three (h : Hash) (run : Steps Signer.image s 3 3 t)
    (entry : s.pc = 0x6d8c ∨ s.pc = 0x6d98) : Charge h s t 0 3 := by
  obtain ⟨path,pre⟩ := short_run h run
    (by rcases entry with e|e <;> rw [e] <;> decide)
    (by rcases entry with e|e <;> rw [e] <;> decide) le_rfl
  exact ⟨fun post ok => .steps path (.next ok),3,pre,by decide⟩

private theorem last_step (h : Hash) (run : Steps Signer.image s 1 c t) (pc : s.pc = 0x6da4) :
    Steps image s 1 c t ∧ Prefix image h ownerStop s t 1 := by
  cases run with
  | step op step tail =>
    cases tail
    have ok : [(0x6da4,1)].all (Direct.valid (Direct.checked [(0x7164,1)])) := by decide +kernel
    have same := (Direct.fetched ok (by rw [pc]; decide) op).1
    have avoid : ¬ ownerStop s := by
      rintro (e|e) <;> rw [e] at pc <;> exact absurd pc (by decide)
    exact ⟨.step same step (.refl _),Prefix.ordinary avoid same step⟩

theorem jump (h : Hash) (run : Steps Signer.image s 1 1 t) (pc : s.pc = 0x6da4) :
    Charge h s t 0 1 := by
  obtain ⟨path,pre⟩ := last_step h run pc
  exact ⟨fun post yes => .steps path (.next yes),1,pre,by decide⟩

#print axioms last_step

#print axioms verified
#print axioms next_pc
#print axioms by_word
#print axioms short_run
#print axioms three
#print axioms jump
end Alias29.U2752.SignerLog.Scan.TargetStages.MenuWindow
