import Uniform2752KeygenLaunch
import Uniform2752AskedReads
import Alias29Rv

/-!
The canonical call list of a stopped self-run (`docs/reduction/SignLogAtRequestTraversal2752.md`,
"One trace lemma for the installed interpreter").

Write `L s n` for the calls of `selfRunUntil im cut n s` under `h`, and `E s n` for its final
state. `calls_split` shows that the first `n + k` steps call exactly `L s n` and then
`L (E s n) k`. The proof is by induction on `n`. A stuck state calls nothing, at any fuel.

So a segment of `n` steps from `s` has one canonical list, `L s n`. `Good A s n` says every call
on it satisfies `A`. `good_split` splits `Good` along the same cut as `calls_split`.

Everything here is generic in the image and the cut. There are no hypotheses.
-/

namespace Alias29.U2752.Canon
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.Asked (calls calls_bind calls_pure)
open ShrincsGolfCandidate.S2795.Machine.Base (ExecCost)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open scoped Classical
set_option autoImplicit false

variable (im : Image) (cut : MachineState → Prop) (h : Hash)

/-- The calls of the first `n` steps. -/
noncomputable def L (s : MachineState) (n : ℕ) : List Query :=
  calls h (selfRunUntil im cut n s)

/-- The state after the first `n` steps. -/
noncomputable def E (s : MachineState) (n : ℕ) : MachineState :=
  (evalWithAnswerFn h (selfRunUntil im cut n s)).1

/-- Every call of the first `n` steps satisfies `A`. -/
def Good (A : Query → Prop) (s : MachineState) (n : ℕ) : Prop :=
  ∀ q ∈ L im cut h s n, A q

/-- A state where the run makes no progress. -/
def Stuck (s : MachineState) : Prop :=
  cut s ∨ fetch im s = none ∨
    (fetch im s = some (.base .ECALL) ∧ ¬ (s.getReg .x5 = 0 ∧ hashArgumentsValid s = true)) ∨
    (∃ i, fetch im s = some i ∧ i ≠ .base .ECALL ∧ ordinaryStep s i = none)

variable {im cut h}

private theorem mapped {α β : Type} (f : α → β) (x : OracleComp HashSpec α) :
    calls h (f <$> x) = calls h x := by
  simp only [map_eq_bind_pure_comp,calls_bind,Function.comp_apply,calls_pure,List.append_nil]

private theorem mapped_eval {α β : Type} (f : α → β) (x : OracleComp HashSpec α) :
    evalWithAnswerFn h (f <$> x) = f (evalWithAnswerFn h x) := by
  simp only [map_eq_bind_pure_comp,evalWithAnswerFn_bind,Function.comp_apply,
    evalWithAnswerFn_pure]

theorem stuck_run {s : MachineState} (st : Stuck im cut s) (m : ℕ) :
    selfRunUntil im cut (m+1) s = pure (s, ExecCost.zero) := by
  rcases st with go | none | ⟨op,bad⟩ | ⟨i,op,ne,step⟩
  · rw [selfRunUntil,if_pos go]
  · by_cases go : cut s
    · rw [selfRunUntil,if_pos go]
    · rw [selfRunUntil,if_neg go,none]
  · by_cases go : cut s
    · rw [selfRunUntil,if_pos go]
    · rw [selfRunUntil,if_neg go,op]
      have : ¬ ((s.getReg .x5 = 0 && hashArgumentsValid s) = true) := by
        simpa using bad
      rw [if_neg this]
  · by_cases go : cut s
    · rw [selfRunUntil,if_pos go]
    · rw [selfRunUntil,if_neg go,op]
      split
      · contradiction
      next eq => exact absurd (Option.some.inj eq) ne
      next j _ eq =>
        have e : i = j := Option.some.inj eq
        subst j
        simp only [step]

theorem stuck_calls {s : MachineState} (st : Stuck im cut s) (m : ℕ) : L im cut h s m = [] := by
  cases m with
  | zero => rfl
  | succ m => unfold L; rw [stuck_run st m,calls_pure]

theorem stuck_end {s : MachineState} (st : Stuck im cut s) (m : ℕ) : E im cut h s m = s := by
  cases m with
  | zero => rfl
  | succ m => unfold E; rw [stuck_run st m,evalWithAnswerFn_pure]

theorem hash_step {s : MachineState} (go : ¬ cut s) (op : fetch im s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true) (m : ℕ) :
    L im cut h s (m+1) = hashInput s :: L im cut h (writeHash s (h (hashInput s))) m ∧
      E im cut h s (m+1) = E im cut h (writeHash s (h (hashInput s))) m := by
  unfold L E
  rw [selfRunUntil,if_neg go,op]
  simp only [mode,valid,decide_true,Bool.and_self,if_true,calls_bind,evalWithAnswerFn_bind,
    evalWithAnswerFn_hQuery,mapped,mapped_eval]
  first | trivial | exact ⟨rfl,rfl⟩

theorem ordinary_step {s t : MachineState} {i : Instruction} (go : ¬ cut s)
    (op : fetch im s = some i) (step : ordinaryStep s i = some t) (m : ℕ) :
    L im cut h s (m+1) = L im cut h t m ∧ E im cut h s (m+1) = E im cut h t m := by
  unfold L E
  rw [selfRunUntil,if_neg go,op]
  split
  · contradiction
  next eq => exact absurd (Option.some.inj eq) (ordinaryStep_ne_ecall step)
  next j _ eq =>
    have e : i = j := Option.some.inj eq
    subst j
    simp only [step,mapped,mapped_eval]
    first | trivial | exact ⟨rfl,rfl⟩

/-- Every state is stuck, issues a hash, or takes an ordinary step. -/
theorem cases_of (s : MachineState) :
    Stuck im cut s ∨
      (¬ cut s ∧ fetch im s = some (.base .ECALL) ∧ s.getReg .x5 = 0 ∧
        hashArgumentsValid s = true) ∨
      (∃ i t, ¬ cut s ∧ fetch im s = some i ∧ ordinaryStep s i = some t) := by
  by_cases go : cut s
  · exact .inl (.inl go)
  rcases op : fetch im s with _ | i
  · exact .inl (.inr (.inl op))
  rcases Classical.em (i = .base .ECALL) with ec | ec
  · subst ec
    by_cases ok : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
    · exact .inr (.inl ⟨go,(by first | exact op | rfl),ok.1,ok.2⟩)
    · exact .inl (.inr (.inr (.inl ⟨(by first | exact op | rfl),ok⟩)))
  rcases st : ordinaryStep s i with _ | t
  · exact .inl (.inr (.inr (.inr ⟨i,(by first | exact op | rfl),ec,st⟩)))
  · exact .inr (.inr ⟨i,t,go,(by first | exact op | rfl),st⟩)

/-- The calls of `n + k` steps are those of the first `n`, then those of `k` more. -/
theorem calls_split (n : ℕ) : ∀ (s : MachineState) (k : ℕ),
    L im cut h s (n+k) = L im cut h s n ++ L im cut h (E im cut h s n) k ∧
      E im cut h s (n+k) = E im cut h (E im cut h s n) k := by
  induction n with
  | zero =>
    intro s k
    rw [Nat.zero_add]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    intro s k
    rw [show n+1+k = (n+k)+1 by omega]
    rcases cases_of (im := im) (cut := cut) s with st | ⟨go,op,mode,valid⟩ | ⟨i,t,go,op,step⟩
    · rw [stuck_calls st,stuck_calls st,stuck_end st,stuck_calls st,stuck_end st,
        stuck_end st]
      exact ⟨rfl,rfl⟩
    · obtain ⟨a1,e1⟩ := hash_step (h := h) go op mode valid (n+k)
      obtain ⟨a2,e2⟩ := hash_step (h := h) go op mode valid n
      obtain ⟨a3,e3⟩ := ih (writeHash s (h (hashInput s))) k
      rw [a1,e1,a2,e2,a3,e3]
      exact ⟨rfl,rfl⟩
    · obtain ⟨a1,e1⟩ := ordinary_step (h := h) go op step (n+k)
      obtain ⟨a2,e2⟩ := ordinary_step (h := h) go op step n
      obtain ⟨a3,e3⟩ := ih t k
      rw [a1,e1,a2,e2,a3,e3]
      exact ⟨rfl,rfl⟩

theorem good_split {A : Query → Prop} {s : MachineState} {n k : ℕ}
    (first : Good im cut h A s n) (next : Good im cut h A (E im cut h s n) k) :
    Good im cut h A s (n+k) := by
  intro q hq
  rw [(calls_split n s k).1] at hq
  rcases List.mem_append.mp hq with a | b
  · exact first q a
  · exact next q b

theorem good_of_split {A : Query → Prop} {s : MachineState} {n k : ℕ}
    (all : Good im cut h A s (n+k)) :
    Good im cut h A s n ∧ Good im cut h A (E im cut h s n) k := by
  refine ⟨fun q hq => all q ?_,fun q hq => all q ?_⟩ <;> rw [(calls_split n s k).1]
  · exact List.mem_append_left _ hq
  · exact List.mem_append_right _ hq

/-- A stuck state is good at every fuel. -/
theorem stuck_good {A : Query → Prop} {s : MachineState} (st : Stuck im cut s) (m : ℕ) :
    Good im cut h A s m := by
  intro q hq
  rw [stuck_calls st] at hq
  cases hq

/-- One hash step is good when its query is. -/
theorem hash_good {A : Query → Prop} {s : MachineState} (go : ¬ cut s)
    (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) (ok : A (hashInput s)) :
    Good im cut h A s 1 := by
  intro q hq
  rw [(hash_step (h := h) go op mode valid 0).1] at hq
  rcases List.mem_cons.mp hq with e | e
  · rw [e]; exact ok
  · change q ∈ ([] : List Query) at e
    cases e

/-- One ordinary step calls nothing. -/
theorem ordinary_good {A : Query → Prop} {s t : MachineState} {i : Instruction}
    (go : ¬ cut s) (op : fetch im s = some i) (step : ordinaryStep s i = some t) :
    Good im cut h A s 1 := by
  intro q hq
  rw [(ordinary_step (h := h) go op step 0).1] at hq
  change q ∈ ([] : List Query) at hq
  cases hq


end Alias29.U2752.Canon
