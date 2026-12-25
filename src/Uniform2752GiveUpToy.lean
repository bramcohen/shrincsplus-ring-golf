import Uniform2752GiveUpReady

/-! Section 3.2. A toy two-stage visit for `RunReach`.

`toyVisit u1 u2` queries `u1` (stage 1) and, only if the answer equals the digest `a`, queries `u2`
(stage 2). It returns `inl .first` on the first failure, `inl .second` on the second.
With `mark`-independent data: `base = ∅`, `foot p .first = {u1}`, `foot p _ = {u1, u2}` otherwise,
`full p = {u1, u2}`. Proved: `outside_fail`, `outside_full` (`RunReach`) and `family` (`Gate` with `lost := pure false`,
so `good` is always true). Left as a hypothesis: `fresh_visit` (see `toyGate`): it is false for this toy, whose visit nearly always fails,
so it stays a hypothesis; the file shows the address fields only. -/

namespace Uniform2752.GiveUp.Toy
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open Uniform2752.GiveUp
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg

/-- Stage 1 reads `u1`; stage 2 reads `u2` only if stage 1 passed. -/
def toyVisit (u1 u2 : Query) (_ : Salt) (a : BitVec 256) (_ : Digest.Place) :
    OracleComp HashSpec (Stage ⊕ Unit) :=
  hQuery u1 >>= fun b1 =>
    if a = b1 then
      hQuery u2 >>= fun b2 => pure (if a = b2 then Sum.inr () else Sum.inl Stage.second)
    else pure (Sum.inl Stage.first)

section
variable {D : Finset Query}

/-- What a run that stops at stage `st` reads. -/
def toyFoot (u1 u2 : Query) : Digest.Place → Stage → Set D := fun _ st =>
  if st = Stage.first then {d | d.val = u1} else {d | d.val = u1 ∨ d.val = u2}

/-- What any run reads. -/
def toyFull (u1 u2 : Query) : Digest.Place → Set D := fun _ => {d | d.val = u1 ∨ d.val = u2}
end

/-! ### The run of the toy visit -/

theorem asked_hQuery (h : Hash) (q : Query) : Uniform2752.Asked.calls h (hQuery q) = [q] := rfl

theorem eval_hQuery' (h : Hash) (q : Query) : evalWithAnswerFn h (hQuery q) = h q := rfl

theorem calls_toy (u1 u2 : Query) (h : Hash) (r : Salt) (a : BitVec 256) (p : Digest.Place) :
    Uniform2752.Asked.calls h (toyVisit u1 u2 r a p) = if a = h u1 then [u1, u2] else [u1] := by
  unfold toyVisit
  rw [Uniform2752.Asked.calls_bind, eval_hQuery', asked_hQuery]
  beta_reduce
  by_cases e : a = h u1
  · simp only [if_pos e]
    rw [Uniform2752.Asked.calls_bind, eval_hQuery', asked_hQuery, Uniform2752.Asked.calls_pure]
    rfl
  · simp only [if_neg e, Uniform2752.Asked.calls_pure]
    rfl

theorem eval_toy (u1 u2 : Query) (h : Hash) (r : Salt) (a : BitVec 256) (p : Digest.Place) :
    evalWithAnswerFn h (toyVisit u1 u2 r a p) =
      if a = h u1 then (if a = h u2 then Sum.inr () else Sum.inl Stage.second)
      else Sum.inl Stage.first := by
  unfold toyVisit
  rw [evalWithAnswerFn_bind, eval_hQuery']
  beta_reduce
  by_cases e : a = h u1
  · simp only [if_pos e]
    rw [evalWithAnswerFn_bind, eval_hQuery']
    beta_reduce
    simp only [evalWithAnswerFn_pure]
  · simp only [if_neg e, evalWithAnswerFn_pure]

/-! ### The static footprint -/

theorem fp_hQuery_bind {β : Type} (u : Query) (f : BitVec 256 → OracleComp HashSpec β) (q : Query) :
    q ∈ footprint (liftM (hQuery u >>= f) : OracleComp World β) ↔
      q = u ∨ ∃ v, q ∈ footprint (liftM (f v) : OracleComp World β) := by
  rw [liftM_bind]
  change q ∈ footprint ((liftM (World.query (.inr u)) : OracleComp World _) >>= _) ↔ _
  rw [mem_footprint_query_inr]
  first | done | exact Iff.rfl

theorem footprint_toy (u1 u2 : Query) (r : Salt) (a : BitVec 256) (p : Digest.Place) (q : Query)
    (hq : q ∈ footprint (liftM (toyVisit u1 u2 r a p) : OracleComp World (Stage ⊕ Unit))) :
    q = u1 ∨ q = u2 := by
  unfold toyVisit at hq
  rw [fp_hQuery_bind] at hq
  rcases hq with e | ⟨v, hv⟩
  · exact Or.inl e
  · by_cases hav : a = v
    · simp only [if_pos hav] at hv
      rw [fp_hQuery_bind] at hv
      rcases hv with e | ⟨w, hw⟩
      · exact Or.inr e
      · simp at hw
    · simp [hav] at hv

/-! ### The obligations -/

section
variable {D : Finset Query} (s : MachineState) (mark : Digest.Mark) (u1 u2 : Query)

theorem toy_outside_fail (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (st : Stage)
    (q : Query) (ev : evalWithAnswerFn h (toyVisit u1 u2 salt a p) = Sum.inl st)
    (hq : q ∈ Uniform2752.Asked.calls h (toyVisit u1 u2 salt a p)) (hD : q ∈ D) :
    (⟨q, hD⟩ : D) ∈ toyFoot u1 u2 p st := by
  rw [calls_toy] at hq
  rw [eval_toy] at ev
  by_cases e : a = h u1
  · rw [if_pos e] at ev
    rw [if_pos e] at hq
    by_cases e2 : a = h u2
    · rw [if_pos e2] at ev
      cases ev
    · rw [if_neg e2] at ev
      have hst : Stage.second = st := Sum.inl.inj ev
      subst hst
      have hq' : q = u1 ∨ q = u2 := by simpa using hq
      simp only [toyFoot]
      rw [if_neg (by intro h; cases h)]
      exact hq'
  · rw [if_neg e] at ev
    rw [if_neg e] at hq
    have hst : Stage.first = st := Sum.inl.inj ev
    subst hst
    have hq' : q = u1 := List.mem_singleton.1 hq
    simp only [toyFoot]
    rw [if_pos trivial]
    exact hq'

theorem toy_outside_full (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (q : Query)
    (hq : q ∈ Uniform2752.Asked.calls h (toyVisit u1 u2 salt a p)) (hD : q ∈ D) :
    (⟨q, hD⟩ : D) ∈ toyFull u1 u2 p := by
  rw [calls_toy] at hq
  by_cases e : a = h u1
  · rw [if_pos e] at hq
    show _ ∨ _
    simpa using hq
  · rw [if_neg e] at hq
    exact Or.inl (List.mem_singleton.1 hq)

theorem toy_family (hu1 : u1 ∉ Set.range (message s)) (hu2 : u2 ∉ Set.range (message s))
    (h : Hash) :
    Uniform2752.Loop.VisitReads (job mark (toyVisit u1 u2)) s (2^25) h := by
  intro n _ a pl q hq hm
  have hq' : q ∈ footprint (liftM (toyVisit u1 u2 (nonce (start (h (seed s))) (2^25) n) a pl) :
      OracleComp World (Stage ⊕ Unit)) := hq
  exfalso
  rcases footprint_toy u1 u2 _ a pl q hq' with e | e
  · rw [e] at hm
    exact hu1 hm
  · rw [e] at hm
    exact hu2 hm

/-- `fresh_visit` for the toy, stated as in `Gate` with `lost := pure false`; NOT proved
(see `toy-notes.md`). -/
def FreshVisit {Out : Type} (visit : Salt → BitVec 256 → Digest.Place →
    OracleComp HashSpec (Stage ⊕ Out)) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit
      (fun x => evalWithAnswerFn (extend D ∅ x.1) (pure false : OracleComp HashSpec Bool) = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
          v.fails w

/-- `RunReach` for the toy: the address facts only. -/
def toyReach : RunReach (D := D) s mark (toyVisit u1 u2) where
  base := ∅
  foot := toyFoot u1 u2
  full := toyFull u1 u2
  outside_fail := fun h salt a p st q ev hq _ hD => toy_outside_fail u1 u2 h salt a p st q ev hq hD
  outside_full := fun h salt a p q hq _ hD => toy_outside_full u1 u2 h salt a p q hq hD

/-- `Gate` for the toy with `lost := pure false`, from `family` and the one hypothesis `fresh`. -/
def toyGate (hu1 : u1 ∉ Set.range (message s)) (hu2 : u2 ∉ Set.range (message s))
    (fresh : FreshVisit (D := D) s mark (toyVisit u1 u2) ∅ (toyFoot u1 u2)) :
    Gate (D := D) s mark (toyVisit u1 u2) (pure false : OracleComp HashSpec Bool) ∅
      (toyFoot u1 u2) where
  good_table := fun x _ => by simp [evalWithAnswerFn_pure]
  good_free := fun fs r x y _ _ => by simp [evalWithAnswerFn_pure]
  family := fun h _ => toy_family s mark u1 u2 hu1 hu2 h
  fresh_visit := fresh

/-- The footprint after a failure at stage 1 is strictly inside the one after stage 2. -/
theorem toy_strict (hne : u1 ≠ u2) (hD2 : u2 ∈ D) (p : Digest.Place) :
    toyFoot (D := D) u1 u2 p Stage.first ⊆ toyFoot u1 u2 p Stage.second ∧
    ∃ d : D, d ∈ toyFoot u1 u2 p Stage.second ∧ d ∉ toyFoot u1 u2 p Stage.first := by
  have f1 : toyFoot (D := D) u1 u2 p Stage.first = {d | d.val = u1} := by simp [toyFoot]
  have f2 : toyFoot (D := D) u1 u2 p Stage.second = {d | d.val = u1 ∨ d.val = u2} := by
    simp [toyFoot]
  rw [f1, f2]
  exact ⟨fun d hd => Or.inl hd, ⟨u2, hD2⟩, Or.inr rfl, fun hd => hne hd.symm⟩

/-- `RunReach` is satisfiable with `foot p 1 = {u1} ⊂ {u1,u2} = foot p 2`. -/
theorem toy_reach_strict (hne : u1 ≠ u2) (hD2 : u2 ∈ D) :
    ∃ R : RunReach (D := D) s mark (toyVisit u1 u2), ∀ p,
      R.foot p Stage.first ⊆ R.foot p Stage.second ∧
      ∃ d : D, d ∈ R.foot p Stage.second ∧ d ∉ R.foot p Stage.first :=
  ⟨toyReach s mark u1 u2, fun p => toy_strict u1 u2 hne hD2 p⟩
end

/-- The give-up bound for the toy, with `fresh` on the real table `tableOf`. -/
theorem toy_gives_up {s : MachineState} {m : Message} {mark : Digest.Mark} (u1 u2 : Query)
    (hu1 : u1 ∉ Set.range (message s)) (hu2 : u2 ∉ Set.range (message s)) (loaded : Loaded s m)
    (fresh : FreshVisit (D := tableOf s m mark (toyVisit u1 u2)) s mark (toyVisit u1 u2) ∅
      (toyFoot u1 u2)) :
    Pr[fun o : Option Unit => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark (toyVisit u1 u2)) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) :=
  gives_up_job_gate (toyReach s mark u1 u2) (toyGate s mark u1 u2 hu1 hu2 fresh) loaded

end
end Uniform2752.GiveUp.Toy

#print axioms Uniform2752.GiveUp.Toy.toy_outside_fail
#print axioms Uniform2752.GiveUp.Toy.toy_outside_full
#print axioms Uniform2752.GiveUp.Toy.toy_family
#print axioms Uniform2752.GiveUp.Toy.toy_strict
#print axioms Uniform2752.GiveUp.Toy.toy_gives_up
