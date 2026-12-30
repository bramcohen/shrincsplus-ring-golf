import SignLogA5Joint2752
import SignLogTraceReplay2752

/-! Exclude the return PC before the joint cut. See SignLogA5FirstReturn2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Clear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Scan.CapBootRange (either)
open Scan.TargetStages.Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s : MachineState} {h : Hash} {k : Nat}

def returnedPC (s : MachineState) : Prop := s.pc = 0x1010

def firstCut (s : MachineState) : Prop := either s ∨ returnedPC s

theorem Inside.beforeCut (here : Inside s) : ¬ firstCut s := by
  have lo := here.1
  unfold firstCut returnedPC either
  rintro ((pc|pc)|pc) <;> rw [pc] at lo <;> exact absurd lo (by decide)

theorem withinFirstCut (stay : Within h s k)
    (live : (evalWithAnswerFn h (Riscv.execute Signer.image k s)).exit = .unfinished) :
    Prefix image h firstCut s (evalWithAnswerFn h (Riscv.execute Signer.image k s)).state k := by
  induction k generalizing s with
  | zero => rw [evaluated_execute_zero]; exact .refl
  | succ n ih =>
    have here := stay 0 (Nat.zero_lt_succ _)
    rw [evaluated_execute_zero] at here
    change Inside s at here
    have go := here.beforeCut
    rcases hf : fetch Signer.image s with _ | i
    · rw [evaluated_fetch_none h n hf] at live
      cases live
    have op := (fetch_eq here).trans hf
    rcases Classical.em (i = .base .ECALL) with e|ne
    · subst i
      by_cases ok : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · have inner : Within h (writeHash s (h (hashInput s))) n := by
          intro j hj
          have a := stay (j+1) (by omega)
          rw [evaluated_hash_step h j hf ok.1 ok.2] at a
          exact a
        rw [evaluated_hash_step h n hf ok.1 ok.2,Execution.charge_exit] at live
        rw [evaluated_hash_step h n hf ok.1 ok.2]
        rw [Nat.succ_eq_add_one n, Nat.add_comm n 1]
        exact (Prefix.hash go op ok.1 ok.2).trans (ih inner live)
      by_cases halt : s.getReg .x5 = 1#64
      · rw [evaluated_halt h n hf halt] at live
        split at live <;> cases live
      by_cases mode : s.getReg .x5 = 0
      · have bad : hashArgumentsValid s = false := by
          cases e : hashArgumentsValid s
          · rfl
          · exact absurd ⟨mode,e⟩ ok
        rw [evaluated_ecall_rejected h n hf mode bad] at live
        cases live
      rw [evaluated_ecall_unsupported h n hf mode halt] at live
      cases live
    rcases hs : ordinaryStep s i with _ | t
    · rw [evaluated_ordinary_none h n hf ne hs] at live
      cases live
    have inner : Within h t n := by
      intro j hj
      have a := stay (j+1) (by omega)
      rw [evaluated_ordinary_step h j hf hs] at a
      exact a
    rw [evaluated_ordinary_step h n hf hs,Execution.charge_exit] at live
    rw [evaluated_ordinary_step h n hf hs]
    rw [Nat.succ_eq_add_one n, Nat.add_comm n 1]
    exact (Prefix.ordinary go op hs).trans (ih inner live)

theorem cutSite (s : MachineState) (i : Instruction) (op : fetch restricted s = some i) :
    ¬ firstCut s ∧ fetch image s = some i := by
  obtain ⟨inside,eq⟩ := forced (s := s) (by rw [op]; simp)
  exact ⟨inside.beforeCut,(fetch_eq inside).trans (eq.symm.trans op)⟩

#print axioms Inside.beforeCut
#print axioms withinFirstCut
#print axioms cutSite
end Alias29.U2752.SignerLog.HT3Clear
