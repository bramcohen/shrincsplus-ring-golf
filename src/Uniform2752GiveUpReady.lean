import Uniform2752GiveUpRunReach

/-! Section 3.2. A stronger `ready` for the give-up leaf, and the gated assumptions about the visit.

Why. `candidate_run` takes `ready n k fs x := fs.length + k = 26 ∧ n ≤ 2^25`, which says nothing
about `x`, so `fresh_visit` is asked for every formal history at every table. Here `ready` also
records what really happened at `x`:

* `Established r fs x` (fs newest first): every entry `f` of `fs` was made by an attempt `n'`
  (`r ≤ n' < 2^25`) whose digest `x.2 (pos n')` selected the place `f.1` from the history older
  than `f` (`Digest.select mark older digest = some f.1`) AND whose real run at the table
  (`evalWithAnswerFn (table s x) (visit ..)` with the nonce of `n'`) stops at `f.2`. The digest is
  recorded together with the stop, so a reader need not re-derive that the stop alone suffices;
* `good x`: the key event did not happen at `x`.

`fresh_visit` and `family` are asked only where `ReadyStrong` holds.

Gate fields: `sep`, `inBase`, `family`, `fresh_visit`. `good_table` and `good_free` are PROVED
(`Gate.good_table`, `Gate.good_free`) from `sep`, `inBase`, `table_visible`, `Free.extend_eq`,
`eval_on_footprint`; nothing is left over there. `sep`/`inBase` are exactly the hypotheses of
`Signing` (`inBase` as in `Signing.signing`, with `D` and `base` generic).

LIMITATION: fresh_visit stays false if a visit reads key coordinates deterministically at a good table.

ADDRESS SEPARATION: the `outside_fail`/`outside_full` fields (and `foot`/`full`) of `RunReach` are
meant for address-separated visits: a call whose address does not name the place puts
place-independent coordinates into `foot` and locks them for every later place. They are
satisfiable by taking unions, but then `fresh_visit` becomes false; they carry content only for
address-separated visits.

UNCONDITIONAL BOUND: with `good` inside `ready`, `ready_start` (an argument of `gives_up_run` and
`gives_up_job_gate`) cannot hold at every table unless the key event is trivial. So the
unconditional bound over all tables is satisfiable only in the ungated case (`lost := pure false`);
the theorem with content is the joint one (`Signing.joint`, `sign_failure_le`, `run_failure_le`:
good key and no output). Any consumer of the old `gives_up_job_run` must move to the joint form.

`fresh_visit` still asserts that on every good-key table no failure of a fresh place comes from base
coordinates: a property the definition of `lost` must deliver.

Ungated case (the toy): `lost := pure false`; `good` is then always true (`evalWithAnswerFn_pure`),
`sep`/`inBase` are trivial (`footprint (pure _) = ∅`), see `Gate.ungated`.

Edits to existing modules that this draft needs (nothing else changes):
* E1 `Uniform2752GiveUpRun`: `ready_start` leaves `RunJob` and becomes an argument of
  `gives_up_run` (`rates_run`, `moves_run` never use it).
* E2 `Uniform2752GiveUpRunReach`: the fields `family` and `fresh_visit` leave `RunReach`; they are
  `Gate.family` and `Gate.fresh_visit` below. `candidate_run` is rebuilt as `candidate_strong`
  with `ready := ReadyStrong`.
* E3 `Uniform2752GiveUpSigning`: `Gate` is built from the `sep`, `inBase` it already has;
  `reads := fun h hl => G.family h hl`, `ready` from `readyStrong_start`. -/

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

/-- Every failed entry of `fs` (newest first) was made by an attempt `n' ≥ r`: its digest selected
the place from the older history, and the real run of that place at the table stops at the stage. -/
def Established (r : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)) : Prop :=
  match fs with
  | [] => True
  | f :: older =>
    (∃ n' : ℕ, r ≤ n' ∧ n' < 2^25 ∧
      Digest.select mark older (x.2 (Refresh.pos (2^25) n')) = some f.1 ∧
      evalWithAnswerFn (RetryPrefix.table s x)
        ((job mark visit).visit (nonce (baseOf s (extend D ∅ x.1)) (2^25) n')
          (x.2 (Refresh.pos (2^25) n')) f.1) = Sum.inl f.2) ∧
    Established r older x

theorem established_cons {r : ℕ} {f : Digest.Place × Stage} {older : History Digest.Place}
    {x : RetryPrefix.Env D (2^25)} :
    Established s mark visit r (f :: older) x ↔
      (∃ n' : ℕ, r ≤ n' ∧ n' < 2^25 ∧
        Digest.select mark older (x.2 (Refresh.pos (2^25) n')) = some f.1 ∧
        evalWithAnswerFn (RetryPrefix.table s x)
          ((job mark visit).visit (nonce (baseOf s (extend D ∅ x.1)) (2^25) n')
            (x.2 (Refresh.pos (2^25) n')) f.1) = Sum.inl f.2) ∧
      Established s mark visit r older x := Iff.rfl

theorem established_mono {r r' : ℕ} (hr : r' ≤ r) :
    ∀ (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      Established s mark visit r fs x → Established s mark visit r' fs x
  | [], _, _ => trivial
  | f :: older, x, h => by
    obtain ⟨⟨n', h1, h2, h3, h4⟩, rest⟩ := (established_cons s mark visit).1 h
    exact (established_cons s mark visit).2 ⟨⟨n', le_trans hr h1, h2, h3, h4⟩, established_mono hr older x rest⟩

/-- `good x`: the key event did not happen at `x` (for a signer, `lost = false` at the table). -/
def ReadyStrong (good : RetryPrefix.Env D (2^25) → Prop) (n k : ℕ) (fs : History Digest.Place)
    (x : RetryPrefix.Env D (2^25)) : Prop :=
  (fs.length + k = 26 ∧ n ≤ 2^25) ∧ Established s mark visit n fs x ∧ good x

theorem readyStrong_start (good : RetryPrefix.Env D (2^25) → Prop) (x : RetryPrefix.Env D (2^25))
    (hx : good x) : ReadyStrong s mark visit good (2^25) 26 [] x :=
  ⟨⟨by simp, le_rfl⟩, trivial, hx⟩

theorem readyStrong_length (good : RetryPrefix.Env D (2^25) → Prop) {n k : ℕ}
    {fs : History Digest.Place} {x : RetryPrefix.Env D (2^25)}
    (hr : ReadyStrong s mark visit good (n+1) (k+1) fs x) : fs.length < 26 := by
  have := hr.1.1
  omega

/-- `ready_next`: the table does not move along a step, so `Established` and `good` are kept; a
retry adds one entry (the place the digest selected and the stop `next_run` reads off), a skip adds
none. No statement about `Free` is needed: `Access.Prefix` carries `ready` only on the support of
the weight, which is constant on `free`-classes (`moves_run` gives `W y = W x`). -/
theorem readyStrong_next (loaded : Loaded s m) (good : RetryPrefix.Env D (2^25) → Prop)
    {n k : ℕ} {fs : History Digest.Place} {x : RetryPrefix.Env D (2^25)}
    (hr : ReadyStrong s mark visit good (n+1) (k+1) fs x) {j : ℕ} {g : History Digest.Place}
    (next : RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g) :
    ReadyStrong s mark visit good n j g x := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  have hn : n < 2^25 := by have := hr.1.2; omega
  rcases next_run (s := s) (m := m) (mark := mark) (visit := visit) loaded len hn x fs k j g next
    with ⟨hj, hg, _⟩ | ⟨hj, p, st, hsel, hev, hg⟩
  · subst hj
    subst hg
    exact ⟨⟨hr.1.1, by omega⟩, established_mono s mark visit (by omega) _ x hr.2.1, hr.2.2⟩
  · subst hj
    subst hg
    refine ⟨⟨by simp only [List.length_cons]; have := hr.1.1; omega, by omega⟩, ?_, hr.2.2⟩
    exact (established_cons s mark visit).2 ⟨⟨n, le_rfl, hn, hsel, hev⟩, established_mono s mark visit (by omega) _ x hr.2.1⟩

/-- What is assumed about the visit, gated by the key event `lost`. `sep` and `inBase` are the
hypotheses of `Signing`; they give `good_table` and `good_free` below. `Established` is part of the
hypothesis of `fresh_visit`, so it is asked only for the tables a run really reaches. -/
structure Gate (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) where
  /-- the key event does not read the message family -/
  sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∉ Set.range (message s)
  /-- the key event's coordinates in the domain are held fixed from the start -/
  inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), ∀ hq : q ∈ D,
    (⟨q, hq⟩ : D) ∈ base
  /-- the message-family part: only where the key event did not happen -/
  family : ∀ h : Hash, evalWithAnswerFn h lost = false →
    Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h
  /-- THE STATEMENT: asked only where the run really is (`ReadyStrong`) -/
  fresh_visit : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
          v.fails w

variable {s m mark visit}

/-- Proved: the key event at `x` is the key event at the table of `x`. -/
theorem Gate.good_table {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} (G : Gate s mark visit lost base foot)
    (x : RetryPrefix.Env D (2^25)) (gx : evalWithAnswerFn (extend D ∅ x.1) lost = false) :
    evalWithAnswerFn (RetryPrefix.table s x) lost = false := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  have vis : Refresh.Visible s 0 x (RetryPrefix.table s x) := table_visible len 0 x
  have e : evalWithAnswerFn (RetryPrefix.table s x) lost =
      evalWithAnswerFn (extend D ∅ x.1) lost :=
    eval_on_footprint lost (fun q hq => vis.outside q (G.sep q hq))
  rw [e]
  exact gx

/-- Proved: a repaint that keeps `lockedRun` keeps the key event. -/
theorem Gate.good_free {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} (G : Gate s mark visit lost base foot)
    (fs : History Digest.Place) (r : ℕ) (x y : RetryPrefix.Env D (2^25))
    (same : Refresh.Free (lockedRun s base foot fs) r x y)
    (gx : evalWithAnswerFn (extend D ∅ x.1) lost = false) :
    evalWithAnswerFn (extend D ∅ y.1) lost = false := by
  have e : evalWithAnswerFn (extend D ∅ x.1) lost = evalWithAnswerFn (extend D ∅ y.1) lost :=
    eval_on_footprint lost (fun q hq =>
      (same.extend_eq (fun hq' => Set.mem_union_left _ (Set.mem_union_left _
        (G.inBase q hq hq')))).symm)
  rw [← e]
  exact gx

/-- `Gate.ungated`: for the toy, `lost := pure false`. `good` is always true, and `sep`, `inBase`
hold since `footprint (pure _) = ∅`; `family`, `fresh_visit` are given in ungated form. -/
theorem Gate.ungated {base : Set D} {foot : Digest.Place → Stage → Set D}
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (fresh : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      ReadyStrong s mark visit (fun _ => True) (n+1) (k+1) fs x →
      ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
        ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
          retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
            v.fails w) :
    Gate s mark visit (pure false) base foot where
  sep := fun q hq => by
    simp only [liftM_pure, footprint_pure] at hq
    exact absurd hq (Finset.notMem_empty q)
  inBase := fun q hq => by
    simp only [liftM_pure, footprint_pure] at hq
    exact absurd hq (Finset.notMem_empty q)
  family := fun h _ => family h
  fresh_visit := fun n k fs x hr => fresh n k fs x ⟨hr.1, hr.2.1, trivial⟩

/-- `family_part_run` with the family asked only where the key event did not happen. -/
theorem family_part_gate {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} (G : Gate s mark visit lost base foot)
    (loaded : Loaded s m) (len : 2^25 ≤ 2^64) {n : ℕ} (hn : n < 2^25)
    (y : RetryPrefix.Env D (2^25)) (gy : evalWithAnswerFn (extend D ∅ y.1) lost = false)
    {p : Digest.Place} {h0 : Hash} {q : Query}
    (hq : q ∈ Uniform2752.Asked.calls h0 ((job mark visit).visit
      (nonce (baseOf s (extend D ∅ y.1)) (2^25) n) (y.2 (Refresh.pos (2^25) n)) p))
    (hm : q ∈ Set.range (message s)) :
    ∃ i : Fin (2^25), i.val < 2^25 - n ∧ q = index s (extend D ∅ y.1) i.val := by
  obtain ⟨base', cur⟩ := table_current (s := s) (m := m) loaded len hn y
  have vis : Refresh.Visible s n y (RetryPrefix.table s y) := table_visible len n y
  have hq0 := Uniform2752.Asked.calls_subset_footprint h0 _ q hq
  have hq' : q ∈ footprint (liftM ((job mark visit).visit
      (nonce (baseOf s (RetryPrefix.table s y)) (2^25) n) (y.2 (Refresh.pos (2^25) n)) p) :
      OracleComp World (Stage ⊕ Out)) := by
    rw [base']
    exact hq0
  obtain ⟨i, hi, e⟩ := G.family (RetryPrefix.table s y) (G.good_table y gy) n hn
    (y.2 (Refresh.pos (2^25) n)) p q hq' hm
  refine ⟨⟨i, by omega⟩, hi, ?_⟩
  have hseed : RetryPrefix.table s y (seed s) = extend D ∅ y.1 (seed s) :=
    vis.outside _ (Refresh.seed_out s)
  rw [e]
  unfold index
  rw [hseed]

end

section
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool}
variable (R : RunReach (D := D) s visit) (G : Gate s mark visit lost R.base R.foot)
  (loaded : Loaded s m)

/-- The candidate with the obligations on the run, `ready := ReadyStrong`. -/
def candidate_strong : RunJob s m D mark visit where
  locked := lockedRun s R.base R.foot
  keep := keepRun s mark R.base R.foot R.full
  ready := ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
  seed_locked := fun fs hq => mem_lockedRun_seed R.base R.foot fs hq rfl
  safe := fun fs a d hd => Set.mem_union_left _ hd
  grow := by
    intro fs p st d hd
    rcases (Set.mem_union _ _ _).1 hd with h | ⟨f, hf, hd'⟩
    · exact Set.mem_union_left _ h
    · exact mem_lockedRun_foot R.base R.foot (List.mem_cons_of_mem _ hf) hd'
  ready_next := fun n k fs x hr j g next =>
    readyStrong_next s m mark visit loaded _ hr next
  ready_length := fun n k fs x hr => readyStrong_length s mark visit _ hr
  move_covers := by
    intro n k fs x hr j g next
    have len : 2^25 ≤ 2^64 := by decide +kernel
    have hn : n < 2^25 := by have := hr.1.2; omega
    rcases next_run (s := s) (m := m) (mark := mark) (visit := visit) loaded len hn x fs k j g
      next with ⟨_, hg, hnone⟩ | ⟨_, p0, st, hsome, hev, hg⟩
    · subst g
      refine ⟨fun hq => mem_lockedRun_seed R.base R.foot _ hq rfl, ?_⟩
      intro p hp
      have hp' : Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = some p := hp
      rw [hnone] at hp'
      cases hp'
    · subst g
      refine ⟨fun hq => mem_lockedRun_seed R.base R.foot _ hq rfl, ?_⟩
      intro p hp q hq
      have hp' : Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = some p := hp
      have e : p = p0 := Option.some.inj (hp'.symm.trans hsome)
      subst e
      refine ⟨fun hm => family_part_gate G loaded len hn x hr.2.2 hq hm, fun hnm hq' => ?_⟩
      exact mem_lockedRun_foot R.base R.foot (List.mem_cons_self ..)
        (R.outside_fail _ _ _ _ st q hev hq hnm hq')
  fresh_covers := by
    intro n k fs x hr o
    have len : 2^25 ≤ 2^64 := by decide +kernel
    have hn : n < 2^25 := by have := hr.1.2; omega
    have cur := Refresh.current (fun _ => lockedRun s R.base R.foot fs) n x o
    have gy : evalWithAnswerFn
        (extend D ∅ (Refresh.refresh (fun _ => lockedRun s R.base R.foot fs) n x o).1) lost =
          false :=
      G.good_free fs _ x _ (Refresh.refreshFree (fun a => Set.Subset.rfl) n x o) hr.2.2
    refine ⟨fun hq => Set.mem_union_left _ (mem_lockedRun_seed R.base R.foot fs hq rfl), ?_⟩
    intro p hp q hq
    have hp'' : Digest.select mark fs
        ((Refresh.refresh (fun _ => lockedRun s R.base R.foot fs) n x o).2 (Refresh.pos (2^25) n))
        = some p := hp
    have hp' : Digest.select mark fs o.1 = some p := by
      rw [cur] at hp''
      exact hp''
    refine ⟨fun hm => family_part_gate G loaded len hn _ gy hq hm, fun hnm hq' => ?_⟩
    have hd : (⟨q, hq'⟩ : D) ∈ R.full p := R.outside_full _ _ _ _ q hq hnm hq'
    by_cases hl : (⟨q, hq'⟩ : D) ∈ lockedRun s R.base R.foot fs
    · exact Set.mem_union_left _ hl
    · refine Set.mem_union_right _ ?_
      intro hk
      rcases (Set.mem_union _ _ _).1 hk with h1 | h2
      · exact hl h1
      · exact h2 p hp' hd
  fresh_visit := fun n k fs x hr a p hp hu => G.fresh_visit n k fs x hr a p hp hu

end

/-- The ungated give-up bound (`lost := pure false`: the key event never happens, `good` is
always true, so `ready_start` holds at every `x`). -/
theorem gives_up_job_gate {Out : Type} {s : MachineState} {m : Message} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    (R : RunReach (D := tableOf s m mark visit) s visit)
    (G : Gate s mark visit (pure false : OracleComp HashSpec Bool) R.base R.foot)
    (loaded : Loaded s m) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  have nolost (h : Hash) : evalWithAnswerFn h (pure false : OracleComp HashSpec Bool) = false := by
    simp [evalWithAnswerFn_pure]
  exact gives_up_run (candidate_strong R G loaded) loaded Finset.subset_union_left
    Finset.subset_union_right
    (fun h => Uniform2752.Loop.local_loop (job mark visit) m s len
      (fun r => Uniform2752.Loop.message_eq loaded r) h (G.family h (nolost h)))
    (fun x => by first | exact readyStrong_start s mark visit _ x (nolost _) | exact ⟨⟨by simp, le_rfl⟩, trivial, nolost _⟩ | (dsimp only [candidate_strong]; exact ⟨⟨by simp, le_rfl⟩, trivial, nolost _⟩))

#print axioms candidate_strong
#print axioms gives_up_job_gate


#print axioms established_mono
#print axioms readyStrong_start
#print axioms readyStrong_length
#print axioms readyStrong_next
#print axioms Gate.good_table
#print axioms Gate.good_free
#print axioms Gate.ungated
#print axioms family_part_gate
end
end Uniform2752.GiveUp
