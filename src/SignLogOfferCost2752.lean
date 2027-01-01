import SignLogOfferBody2752
import VerificationFixedHash

/-! See docs/reduction/SignLogOfferCost2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.Asked (calls calls_pure)
open TargetStages.Issue (observe Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Hash} {cut : MachineState → Prop} {s t u : MachineState} {n m k c d : Nat}

private theorem ordinary_of_empty (cost : observe image h cut n s = (t,n))
    (empty : calls h (selfRunUntil image cut n s) = []) :
    ∃ c, Steps image s n c t := by
  induction n generalizing s with
  | zero =>
    have e : s = t := congrArg Prod.fst cost
    subst t
    exact ⟨0,.refl _⟩
  | succ n ih =>
    have done := cost
    unfold observe at cost
    rw [selfRunUntil] at cost
    split at cost
    · have bad : 0 = n+1 := congrArg Prod.snd cost
      omega
    next go =>
      split at cost
      · have bad : 0 = n+1 := congrArg Prod.snd cost
        omega
      · rename_i op
        split at cost
        · rename_i ok
          simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
          rw [TracePrefix.hash (h := h) go op ok.1 ok.2 n] at empty
          contradiction
        · have bad : 0 = n+1 := congrArg Prod.snd cost
          omega
      · rename_i i _ op
        split at cost
        · have bad : 0 = n+1 := congrArg Prod.snd cost
          omega
        · rename_i v act
          rw [TracePrefix.ordinary (h := h) go op act n,List.nil_append] at empty
          have one := Prefix.ordinary (h := h) go op act n
          rw [one] at done
          have tail : observe image h cut n v = (t,n) := by
            apply Prod.ext
            · have first := congrArg Prod.fst done
              exact first
            · have e : 1 + (observe image h cut n v).2 = n+1 := congrArg Prod.snd done
              change (observe image h cut n v).2 = n
              omega
          obtain ⟨c,run⟩ := ih tail empty
          exact ⟨_,.step op act run⟩

#print axioms ordinary_of_empty

theorem recover (path : Prefix image h cut s t n) (trace : TracePrefix h cut s t n []) :
    ∃ c, Steps image s n c t := by
  have a := path 0
  have b := trace 0
  rw [Nat.zero_add] at a b
  rw [selfRunUntil,calls_pure] at b
  exact ordinary_of_empty (h := h) (cut := cut) a b

theorem subtract {im : Image} (pre : Steps im s n c u) (all : Steps im s m d t)
    (len : m = n+k) : ∃ cost, Steps im u k cost t ∧ d = c+cost := by
  induction pre generalizing m d with
  | refl =>
    rw [Nat.zero_add] at len
    subst m
    exact ⟨_,all,(Nat.zero_add _).symm⟩
  | @step s v u i n c op act rest ih =>
    cases all with
    | refl => omega
    | step read step tail =>
      rw [op] at read
      cases read
      rw [act] at step
      cases step
      obtain ⟨cost,run,e⟩ := ih tail (by omega)
      exact ⟨cost,run,by omega⟩

theorem max_cycles {im : Image} (run : Steps im s n c t) : c ≤ 4*n := by
  induction run with
  | refl => exact le_rfl
  | @step s t u i n c _ _ _ ih =>
    have : instructionCycles i ≤ 4 := by unfold instructionCycles; split <;> omega
    omega

end Alias29.U2752.SignerLog.Scan.Offers
