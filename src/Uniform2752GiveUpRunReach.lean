import Uniform2752GiveUpRun

/-! Section 3.2. What is assumed about the visit, with the footprint of a failed visit taken along
its own run. `foot p stage` is where a visit at `p` that stops at `stage` reads; `full p` covers
every run of a visit at `p`, and is protected only for the fresh redraw. `base` is held fixed from
the start (the key event, for a signer). -/

namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg

section
variable {Out : Type} (s : MachineState) (m : Message) {D : Finset Query}
  (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- The base set, the seed query, and the queries of the run of every failed visit. -/
def lockedRun (base : Set D) (foot : Digest.Place → Stage → Set D)
    (fs : History Digest.Place) : Set D :=
  base ∪ {d | d.val = seed s} ∪ {d | ∃ f ∈ fs, d ∈ foot f.1 f.2}

/-- A fresh digest also keeps every coordinate outside the footprint of the place it selects. -/
def keepRun (base : Set D) (foot : Digest.Place → Stage → Set D) (full : Digest.Place → Set D)
    (fs : History Digest.Place) (a : BitVec 256) : Set D :=
  lockedRun s base foot fs ∪ {d | ∀ p, Digest.select mark fs a = some p → d ∉ full p}

/-- What is still assumed about the visit (address fields only; `family` and `fresh_visit` are
`Gate` fields, in `Uniform2752GiveUpReady`, which imports this module). -/
structure RunReach where
  base : Set D
  foot : Digest.Place → Stage → Set D
  full : Digest.Place → Set D
  /-- a run that stops at `st` calls outside the message family only inside `foot p st` -/
  outside_fail : ∀ (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (st : Stage)
    (q : Query), evalWithAnswerFn h (visit salt a p) = Sum.inl st →
    q ∈ Uniform2752.Asked.calls h (visit salt a p) → q ∉ Set.range (message s) →
    ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ foot p st
  /-- any run at `p` calls outside the message family only inside `full p` -/
  outside_full : ∀ (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (q : Query),
    q ∈ Uniform2752.Asked.calls h (visit salt a p) → q ∉ Set.range (message s) →
    ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ full p

variable {s m mark visit}

theorem mem_lockedRun_seed (base : Set D) (foot : Digest.Place → Stage → Set D)
    (fs : History Digest.Place) {q : Query} (hq : q ∈ D) (e : q = seed s) :
    (⟨q, hq⟩ : D) ∈ lockedRun s base foot fs :=
  Set.mem_union_left _ (Set.mem_union_right _ e)

theorem mem_lockedRun_foot (base : Set D) (foot : Digest.Place → Stage → Set D)
    {fs : History Digest.Place} {f : Digest.Place × Stage} (hf : f ∈ fs) {d : D}
    (hd : d ∈ foot f.1 f.2) : d ∈ lockedRun s base foot fs :=
  Set.mem_union_right _ ⟨f, hf, hd⟩

/-- A retry names the selected place, the failed stage, and that the run stopped there. -/
theorem step_retry_run {Pl Out' : Type} (J : Job Pl Out') (m : Message) (base : Salt)
    (top : ℕ) (h : Hash) (n : ℕ) (fs g : History Pl)
    (e : Uniform2752.Loop.step J m base top h n fs = .retry g) :
    ∃ p st, J.select fs (h (msg (nonce base top n) m)) = some p ∧
      evalWithAnswerFn h (J.visit (nonce base top n) (h (msg (nonce base top n) m)) p) =
        Sum.inl st ∧ g = (p, st) :: fs := by
  unfold Uniform2752.Loop.step at e
  cases hs : J.select fs (h (msg (nonce base top n) m)) with
  | none =>
    simp only [hs] at e
    cases e
  | some p =>
    simp only [hs] at e
    rcases hv : evalWithAnswerFn h (J.visit (nonce base top n) (h (msg (nonce base top n) m)) p)
      with st | b
    · simp only [hv] at e
      exact ⟨p, st, rfl, hv, (Decision.retry.inj e).symm⟩
    · simp only [hv] at e
      cases e

/-- Either the digest selects nothing, or it selects a place whose run stops at a stage. -/
theorem next_run (loaded : Loaded s m) (len : 2^25 ≤ 2^64) {n : ℕ} (hn : n < 2^25)
    (x : RetryPrefix.Env D (2^25)) (fs : History Digest.Place) (k j : ℕ) (g : History Digest.Place)
    (next : RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g) :
    (j = k + 1 ∧ g = fs ∧ Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = none) ∨
    (j = k ∧ ∃ p st, Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = some p ∧
      evalWithAnswerFn (RetryPrefix.table s x) ((job mark visit).visit
        (nonce (baseOf s (extend D ∅ x.1)) (2^25) n) (x.2 (Refresh.pos (2^25) n)) p) =
          Sum.inl st ∧ g = (p, st) :: fs) := by
  obtain ⟨base, cur⟩ := table_current (s := s) (m := m) loaded len hn x
  generalize hd : RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x = d at next
  cases next with
  | skip _ =>
    left
    have e : Uniform2752.Loop.step (job mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
        (RetryPrefix.table s x) n fs = .skip _ := hd
    obtain ⟨hs, hg⟩ := step_skip_sel _ _ _ _ _ _ _ _ e
    rw [cur] at hs
    exact ⟨rfl, hg, hs⟩
  | retry _ =>
    right
    have e : Uniform2752.Loop.step (job mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
        (RetryPrefix.table s x) n fs = .retry _ := hd
    obtain ⟨p, st, hs, hv, hg⟩ := step_retry_run _ _ _ _ _ _ _ _ e
    rw [cur] at hs
    rw [cur, base] at hv
    exact ⟨rfl, p, st, hs, hv, hg⟩

end
end
end Uniform2752.GiveUp
