import SignLogHeapMeasure2752

/-!
The run of one search when every phase rule has a determined successor (deterministic restatement
of `Phases.run`, see `docs/reduction/LowerSearchDet2752.md`).

`DetPhases l h` is `Phases l h` with the successor configuration and the emitted queries given as
functions `next` and `calls` of the configuration, instead of existentials of each step.

* `DetPhases.trail P c n`: the queries of the first `n` steps from `c`, the concatenation of
  `calls (next^[m] c)` for `m < n`.
* `DetPhases.run`: from a realized `c` there is a first index `n` with `Done (next^[n] c)`, and
  the image reaches a realization of `next^[n] c` with trace `trail c n` and steps at most the
  growth of `spent`.
* `first_unique`: the first index at which an orbit satisfies a predicate is unique.
* `DetPhases.pair`: two realizations of the same configuration stop at the same index, so at the
  same terminal configuration, and emit the same query list. Each keeps its own end state,
  length and step bound.

Hypotheses: the fields of `DetPhases`. Jointly satisfiable: the system with `Done` true
everywhere, `next = id` and `calls = []`.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false

/-- Phase rules with determined successors. -/
structure DetPhases (l : Layer) (h : Hash) where
  C : Type
  Real : C → MachineState → Prop
  Done : C → Prop
  lt : C → C → Prop
  wf : WellFounded lt
  spent : C → ℕ
  next : C → C
  calls : C → List Query
  rule : ∀ c s, Real c s → ¬ Done c → lt (next c) c ∧
    ∃ t k, Real (next c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (calls c) ∧
      k + spent c ≤ spent (next c)

namespace DetPhases
variable {l : Layer} {h : Hash} (P : DetPhases l h)

/-- The queries of the first `n` steps from `c`. -/
def trail : P.C → ℕ → List Query
  | _, 0 => []
  | c, n + 1 => P.calls c ++ trail (P.next c) n

theorem trail_succ (c : P.C) (n : ℕ) : P.trail c (n + 1) = P.calls c ++ P.trail (P.next c) n := rfl

/-- From a realized configuration the run reaches the first terminal configuration of the orbit. -/
theorem run (c : P.C) :
    ∀ s, P.Real c s → ∃ n t k, P.Done (P.next^[n] c) ∧ (∀ m < n, ¬ P.Done (P.next^[m] c)) ∧
      P.Real (P.next^[n] c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (P.trail c n) ∧
      k + P.spent c ≤ P.spent (P.next^[n] c) := by
  induction c using P.wf.induction with
  | _ c ih =>
    intro s hs
    by_cases d : P.Done c
    · exact ⟨0,s,0,d,fun m hm => absurd hm (by omega),hs,Prefix.refl,TracePrefix.refl,by simp⟩
    · obtain ⟨lt1,t1,k1,r1,p1,q1,sp1⟩ := P.rule c s hs d
      obtain ⟨n,t2,k2,d2,m2,r2,p2,q2,sp2⟩ := ih (P.next c) lt1 t1 r1
      refine ⟨n+1,t2,k1+k2,?_,?_,?_,p1.trans p2,?_,?_⟩
      · rw [Function.iterate_succ_apply]; exact d2
      · intro m hm
        rcases m with _|m
        · exact d
        · rw [Function.iterate_succ_apply]; exact m2 m (by omega)
      · rw [Function.iterate_succ_apply]; exact r2
      · rw [trail_succ]; exact q1.trans q2
      · rw [Function.iterate_succ_apply]; omega

end DetPhases

/-- The first index at which an orbit satisfies `D` is unique. -/
theorem first_unique {C : Type} {f : C → C} {D : C → Prop} {c : C} {n₁ n₂ : ℕ}
    (d₁ : D (f^[n₁] c)) (m₁ : ∀ m < n₁, ¬ D (f^[m] c))
    (d₂ : D (f^[n₂] c)) (m₂ : ∀ m < n₂, ¬ D (f^[m] c)) : n₁ = n₂ := by
  rcases Nat.lt_trichotomy n₁ n₂ with lt | eq | gt
  · exact absurd d₁ (m₂ n₁ lt)
  · exact eq
  · exact absurd d₂ (m₁ n₂ gt)

namespace DetPhases
variable {l : Layer} {h : Hash} (P : DetPhases l h)

/-- Two realizations of one configuration stop at the same terminal configuration and emit the
same queries. -/
theorem pair (c : P.C) {s₁ s₂ : MachineState} (r₁ : P.Real c s₁) (r₂ : P.Real c s₂) :
    ∃ n, P.Done (P.next^[n] c) ∧
      (∃ t k, P.Real (P.next^[n] c) t ∧
        Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s₁ t k ∧
        TracePrefix h (SignerLog.Scan.TargetStages.stop l) s₁ t k (P.trail c n) ∧
        k + P.spent c ≤ P.spent (P.next^[n] c)) ∧
      (∃ t k, P.Real (P.next^[n] c) t ∧
        Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s₂ t k ∧
        TracePrefix h (SignerLog.Scan.TargetStages.stop l) s₂ t k (P.trail c n) ∧
        k + P.spent c ≤ P.spent (P.next^[n] c)) := by
  obtain ⟨n₁,t₁,k₁,d₁,m₁,q₁,p₁,tr₁,sp₁⟩ := P.run c s₁ r₁
  obtain ⟨n₂,t₂,k₂,d₂,m₂,q₂,p₂,tr₂,sp₂⟩ := P.run c s₂ r₂
  have e := first_unique d₁ m₁ d₂ m₂
  subst e
  exact ⟨n₁,d₁,⟨t₁,k₁,q₁,p₁,tr₁,sp₁⟩,⟨t₂,k₂,q₂,p₂,tr₂,sp₂⟩⟩

end DetPhases
end Alias29.U2752.LogHeap.Logical
