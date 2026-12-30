import SignLogUntilPrefix2752
import Uniform2752ReaderProgram

/-! The universal stopped prefix is testable at its own length.
ReaderMeasureSpace2752, discharging the owner test. -/
namespace Uniform2752.Reader.Prep.Measure.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix observe)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.Reader.Program (queryList queryList_cons)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

variable {im : Image} {h g : Hash} {stop : MachineState → Prop} {s t : MachineState} {n : ℕ}

theorem first_step (obs : observe im h stop (n+1) s = (t,n+1)) :
    ∃ u, Prefix im h stop s u 1 := by
  have stuck (e : observe im h stop (n+1) s = (s,0)) : False := by
    have := (Prod.mk.inj (obs.symm.trans e)).2
    omega
  by_cases go : stop s
  · exact (stuck (by unfold observe; rw [selfRunUntil,if_pos go] <;> rfl)).elim
  cases hf : fetch im s with
  | none => exact (stuck (by unfold observe; rw [selfRunUntil,if_neg go,hf] <;> rfl)).elim
  | some i =>
    by_cases call : i = .base .ECALL
    · subst i
      by_cases ok : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · exact ⟨_,Prefix.hash go hf ok.1 ok.2⟩
      refine (stuck ?_).elim
      unfold observe
      rw [selfRunUntil,if_neg go,hf]
      dsimp only
      have bad : ¬ (decide (s.getReg .x5 = 0) && hashArgumentsValid s) = true := by
        simpa using ok
      rw [if_neg bad] <;> rfl
    cases ho : ordinaryStep s i with
    | some u => exact ⟨u,Prefix.ordinary go hf ho⟩
    | none =>
      refine (stuck ?_).elim
      unfold observe
      rw [selfRunUntil,if_neg go,hf]
      split
      · contradiction
      next e => exact absurd (Option.some.inj e) call
      next j _ e =>
        have same : i = j := Option.some.inj e
        subst j
        rw [ho] <;> rfl

theorem exact_prefix :
    Prefix im h stop s t n ↔ observe im h stop n s = (t,n) := by
  constructor
  · intro p
    have e := p 0
    rw [Nat.zero_add] at e
    exact e
  · induction n generalizing s with
    | zero =>
      intro e
      change ((s,0) : MachineState × ℕ) = (t,0) at e
      have eq := (Prod.mk.inj e).1
      subst t
      exact Prefix.refl
    | succ n ih =>
      intro e
      obtain ⟨u,path⟩ := first_step e
      have pair := Prod.mk.inj ((path n).symm.trans e)
      have count : 1 + (observe im h stop n u).2 = n+1 := pair.2
      have next : observe im h stop n u = (t,n) := Prod.ext pair.1 (by omega)
      rw [show n+1 = 1+n by omega]
      exact path.trans (ih next)

theorem replay {β : Type} (p : OracleComp HashSpec β)
    (same : ∀ q ∈ queryList h p, h q = g q) :
    evalWithAnswerFn h p = evalWithAnswerFn g p := by
  induction p using OracleComp.inductionOn with
  | pure b => rfl
  | query_bind q f ih =>
    rw [queryList_cons] at same
    have head := same q List.mem_cons_self
    change evalWithAnswerFn h (f (h q)) = evalWithAnswerFn g (f (g q))
    rw [← head]
    exact ih (h q) fun a ha => same a (List.mem_cons_of_mem _ ha)

theorem prefix_iff (same : ∀ q ∈ queryList h (selfRunUntil im stop n s), h q = g q) :
    Prefix im h stop s t n ↔ Prefix im g stop s t n := by
  rw [exact_prefix,exact_prefix]
  unfold observe
  rw [replay _ same]

#print axioms first_step
#print axioms exact_prefix
#print axioms replay
#print axioms prefix_iff
end
end Uniform2752.Reader.Prep.Measure.Owner
