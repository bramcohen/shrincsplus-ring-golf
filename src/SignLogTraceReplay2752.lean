import SignLogHeadTrace2752

/-!
Replay of a stopped run under another hash (transcription of
`SignLogInstalledGridLowerSetup2752.md` §3, the per-trace replay).

* `Prefix.cancel`, `TracePrefix.cancel`: remove a first step from a prefix.
* `Prefix.split`: a prefix of positive length starts with a fetched ordinary step or a valid
  HASH call, away from the cut.
* `replay`: a run `Prefix image h₁ cut s t n` with `TracePrefix h₁ cut s t n qs` is also a run
  under any `h₂` that agrees with `h₁` on the list `qs` (by induction on the actual steps: an
  ordinary step does not read the hash; a HASH request is the head of the remaining list).
  The same end state, length and ordered list, repeats included.
* `glue h₁ h₂ qs₁`: `h₁` on `qs₁`, `h₂` elsewhere. `glue_left`: it agrees with `h₁` on `qs₁`;
  `glue_right`: it agrees with `h₂` on `qs₂` when `h₁` and `h₂` agree on the common requests.
  `replay_glue`: two runs (under `h₁` and `h₂`) both replay under the one hash `glue h₁ h₂ qs₁`.
* `end_unique`: two prefixes from one state under one hash that both end at an `Endpoint`
  (a cut state or a halt call) have the same end state, the same length and the same list.

Hypotheses are the named run facts and agreement on the requests that run made; every
statement holds for the actual runs, with no assumption that two request lists agree.
-/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Uniform2752.Asked (calls calls_bind calls_pure)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {im : Image} {h h₁ h₂ : Hash} {cut : MachineState → Prop}
    {s t u : MachineState} {n : ℕ} {qs rs : List Query}

theorem observe_zero (im : Image) (h : Hash) (cut : MachineState → Prop) (s : MachineState) :
    observe im h cut 0 s = (s,0) := rfl

theorem calls_zero (h : Hash) (cut : MachineState → Prop) (s : MachineState) :
    calls h (selfRunUntil image cut 0 s) = [] := rfl

theorem Prefix.cancel (a : Prefix im h cut s u 1) (b : Prefix im h cut s t (n+1)) :
    Prefix im h cut u t n := by
  intro k
  have e := b k
  rw [show k + (n+1) = (k+n) + 1 by omega,a (k+n)] at e
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  exact Prod.ext e1 (by simp only at e2 ⊢; omega)

theorem TracePrefix.cancel (a : TracePrefix h cut s u 1 rs)
    (b : TracePrefix h cut s t (n+1) qs) :
    qs = rs ++ calls h (selfRunUntil image cut n u) ∧
      TracePrefix h cut u t n (calls h (selfRunUntil image cut n u)) := by
  have e0 := b 0
  rw [show 0 + (n+1) = n + 1 by omega,a n,calls_zero,List.append_nil] at e0
  refine ⟨e0.symm,fun k => ?_⟩
  have e := b k
  rw [show k + (n+1) = (k+n) + 1 by omega,a (k+n),e0.symm,List.append_assoc] at e
  exact List.append_cancel_left e

theorem Prefix.zero (b : Prefix im h cut s t 0) : s = t := by
  have e := congrArg Prod.fst (b 0)
  simpa [observe_zero] using e

theorem TracePrefix.zero (b : TracePrefix h cut s t 0 qs) : qs = [] := by
  have e := b 0
  rw [calls_zero,calls_zero,List.append_nil] at e
  exact e.symm

/-- A prefix of positive length starts with an ordinary step or a valid HASH call. -/
theorem Prefix.split (b : Prefix im h cut s t (n+1)) :
    ¬ cut s ∧ ∃ i, fetch im s = some i ∧
      ((i = .base .ECALL ∧ s.getReg .x5 = 0 ∧ hashArgumentsValid s = true) ∨
        ∃ u, ordinaryStep s i = some u) := by
  have key : observe im h cut (n+1) s = (s,0) → False := by
    intro e
    have e' := b 0
    rw [Nat.zero_add,e] at e'
    have := congrArg Prod.snd e'
    simp only at this
    omega
  by_cases go : cut s
  · exact (key (by unfold observe; rw [selfRunUntil,if_pos go]; rfl)).elim
  refine ⟨go,?_⟩
  cases hf : fetch im s with
  | none => exact (key (by unfold observe; rw [selfRunUntil,if_neg go,hf]; rfl)).elim
  | some i =>
    rcases Classical.em (i = .base .ECALL) with ie | ie
    · subst ie
      rcases Classical.em (s.getReg .x5 = 0 ∧ hashArgumentsValid s = true) with m | m
      · exact ⟨_,rfl,.inl ⟨rfl,m.1,m.2⟩⟩
      · refine (key ?_).elim
        unfold observe
        rw [selfRunUntil,if_neg go,hf]
        dsimp only
        rw [if_neg (by simpa using m)]
        rfl
    · cases ho : ordinaryStep s i with
      | some u => exact ⟨i,rfl,.inr ⟨u,ho⟩⟩
      | none =>
        refine (key ?_).elim
        unfold observe
        rw [selfRunUntil,if_neg go,hf]
        split
        · contradiction
        next eq => exact absurd (Option.some.inj eq) ie
        next j _ eq =>
          have e : i = j := Option.some.inj eq
          subst j
          rw [ho]
          rfl

/-- Replay of one run under any hash that agrees on the requests it made. -/
theorem replay : ∀ {n : ℕ} {s : MachineState} {qs : List Query},
    Prefix image h₁ cut s t n → TracePrefix h₁ cut s t n qs → (∀ q ∈ qs, h₂ q = h₁ q) →
      Prefix image h₂ cut s t n ∧ TracePrefix h₂ cut s t n qs
  | 0, s, qs, p, tr, _ => by
    obtain rfl := p.zero
    obtain rfl := tr.zero
    exact ⟨Prefix.refl,TracePrefix.refl⟩
  | n+1, s, qs, p, tr, ag => by
    obtain ⟨go,i,op,cs⟩ := p.split
    rcases cs with ⟨rfl,mode,valid⟩ | ⟨u,step⟩
    · have p1 := Prefix.hash (im := image) (h := h₁) go op mode valid
      have t1 := TracePrefix.hash (h := h₁) go op mode valid
      obtain ⟨eq,tr'⟩ := t1.cancel tr
      have hq : h₂ (hashInput s) = h₁ (hashInput s) := ag _ (by rw [eq]; simp)
      obtain ⟨p₂,t₂⟩ := replay (p1.cancel p) tr' (fun q hq' => ag q (by rw [eq]; simp [hq']))
      have p2 := Prefix.hash (im := image) (h := h₂) go op mode valid
      have t2 := TracePrefix.hash (h := h₂) go op mode valid
      rw [hq] at p2 t2
      rw [show n + 1 = 1 + n by omega,eq]
      exact ⟨p2.trans p₂,t2.trans t₂⟩
    · have p1 := Prefix.ordinary (im := image) (h := h₁) go op step
      have t1 := TracePrefix.ordinary (h := h₁) go op step
      obtain ⟨eq,tr'⟩ := t1.cancel tr
      rw [List.nil_append] at eq
      obtain ⟨p₂,t₂⟩ := replay (p1.cancel p) tr' (fun q' hq' => ag q' (by rw [eq]; exact hq'))
      rw [show n + 1 = 1 + n by omega,eq,← List.nil_append (calls h₁ _)]
      exact ⟨(Prefix.ordinary go op step).trans p₂,(TracePrefix.ordinary go op step).trans t₂⟩

/-- `h₁` on the list `qs₁`, `h₂` elsewhere. -/
def glue (h₁ h₂ : Hash) (qs₁ : List Query) : Hash := fun q => if q ∈ qs₁ then h₁ q else h₂ q

theorem glue_left (qs₁ : List Query) : ∀ q ∈ qs₁, glue h₁ h₂ qs₁ q = h₁ q :=
  fun q hq => if_pos hq

theorem glue_right {qs₁ qs₂ : List Query} (common : ∀ q ∈ qs₁, q ∈ qs₂ → h₁ q = h₂ q) :
    ∀ q ∈ qs₂, glue h₁ h₂ qs₁ q = h₂ q := by
  intro q hq
  unfold glue
  split_ifs with m
  · exact common q m hq
  · rfl

/-- Two runs whose hashes agree on their common requests replay under one hash. -/
theorem replay_glue {s₁ s₂ t₁ t₂ : MachineState} {n₁ n₂ : ℕ} {qs₁ qs₂ : List Query}
    (p₁ : Prefix image h₁ cut s₁ t₁ n₁) (tr₁ : TracePrefix h₁ cut s₁ t₁ n₁ qs₁)
    (p₂ : Prefix image h₂ cut s₂ t₂ n₂) (tr₂ : TracePrefix h₂ cut s₂ t₂ n₂ qs₂)
    (common : ∀ q ∈ qs₁, q ∈ qs₂ → h₁ q = h₂ q) :
    (Prefix image (glue h₁ h₂ qs₁) cut s₁ t₁ n₁ ∧ TracePrefix (glue h₁ h₂ qs₁) cut s₁ t₁ n₁ qs₁) ∧
      (Prefix image (glue h₁ h₂ qs₁) cut s₂ t₂ n₂ ∧
        TracePrefix (glue h₁ h₂ qs₁) cut s₂ t₂ n₂ qs₂) :=
  ⟨replay p₁ tr₁ (glue_left qs₁),replay p₂ tr₂ (glue_right common)⟩

theorem calls_endpoint (h : Hash) (done : Endpoint image cut t) (k : ℕ) :
    calls h (selfRunUntil image cut k t) = [] := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [selfRunUntil]
    split
    · rfl
    next no =>
      obtain ⟨op,mode⟩ := Or.resolve_left done no
      rw [op]
      simp only [mode,show decide ((1 : Word) = 0) = false by decide,Bool.false_and]
      rfl

/-- Two prefixes from one state under one hash that end at endpoints coincide. -/
theorem end_unique {t₁ t₂ : MachineState} {n₁ n₂ : ℕ} {qs₁ qs₂ : List Query}
    (p₁ : Prefix image h cut s t₁ n₁) (d₁ : Endpoint image cut t₁)
    (p₂ : Prefix image h cut s t₂ n₂) (d₂ : Endpoint image cut t₂)
    (tr₁ : TracePrefix h cut s t₁ n₁ qs₁) (tr₂ : TracePrefix h cut s t₂ n₂ qs₂) :
    t₁ = t₂ ∧ n₁ = n₂ ∧ qs₁ = qs₂ := by
  have a := p₁ n₂
  have b := p₂ n₁
  rw [Endpoint.observe_eq d₁] at a
  rw [Endpoint.observe_eq d₂,Nat.add_comm] at b
  rw [a] at b
  obtain ⟨e1,e2⟩ := Prod.mk.inj b
  refine ⟨e1,by simp only at e2; omega,?_⟩
  have c := tr₁ n₂
  have d := tr₂ n₁
  rw [calls_endpoint h d₁,List.append_nil] at c
  rw [calls_endpoint h d₂,List.append_nil,Nat.add_comm,c] at d
  exact d

end

end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
