import Uniform2752GiveUpTable

/-!
The physical selector in `SignGiveUpCover2752` differs from `Digest.select`. To use the
run-based lock with that selector, both the observed move and the fresh keep set must follow
the same job. Here `J` is arbitrary. The outside reads come from `TableReach` for its visit.
The message read premise is local to the selected attempt and its actual calls.

* `move_covers` uses the footprint of the failed stage recorded by this attempt. `move_eq`
  preserves its exact decision, including the failure record.
* `fresh_covers` uses the full footprint only for the place picked on the fresh digest.
  `refresh_eq` identifies the resulting attempt with the comparison frame for the same job.
-/

namespace Uniform2752.GiveUp.SelectorReads
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open scoped Classical
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream

variable {Out : Type} {D : Finset Query} {s : MachineState} {m : Message}
  {n k j : ℕ} {fs g : History Digest.Place} {x y : RetryPrefix.Env D (2^25)}

variable (J : Job Digest.Place Out) (R : TableReach (D := D) s J.visit)

/-- On a skip keep everything. Otherwise repaint only the selected place outside the lock. -/
def keep (fs : History Digest.Place) (a : BitVec 256) : Set D :=
  lockedRun s R.base R.foot fs ∪ {d | ∀ p, J.select fs a = some p → d ∉ R.full p}

/-- Only message calls made on this run must refer to the visible digest prefix. -/
def PrefixReads (s : MachineState) (n : ℕ) (fs : History Digest.Place)
    (x : RetryPrefix.Env D (2^25)) (h : Hash) : Prop :=
  ∀ p, J.select fs (x.2 (Refresh.pos (2^25) n)) = some p → ∀ q,
    q ∈ Asked.calls h (J.visit (nonce (baseOf s (extend D ∅ x.1)) (2^25) n)
      (x.2 (Refresh.pos (2^25) n)) p) →
    q ∈ Set.range (message s) → ∃ i : Fin (2^25), i.val < 2^25 - n ∧
      q = index s (extend D ∅ x.1) i.val

/-- The usual static message bound at the outside table suffices for any run with its seed. -/
theorem prefixReads_of_visit (hn : n < 2^25)
    (reads : Loop.VisitReads J s (2^25) (extend D ∅ x.1)) (h : Hash) :
    PrefixReads J s n fs x h := by
  intro p _ q call family
  obtain ⟨i, hi, eq⟩ := reads n hn (x.2 (Refresh.pos (2^25) n)) p q
    (Asked.calls_subset_footprint h _ q call) family
  exact ⟨⟨i, by omega⟩, hi, eq⟩

/-- A skip needs only the seed. A retry protects the calls of the selected visit at its stop. -/
theorem move_covers (loaded : Loaded s m) (hn : n < 2^25)
    (prefixReads : PrefixReads J s n fs x (RetryPrefix.table s x))
    (next : RetryPrefix.Next k (RetryPrefix.attempt J m s D (2^25) n k fs x) j g) :
    Refresh.RunCovers J s n fs x (lockedRun s R.base R.foot g) (RetryPrefix.table s x) := by
  refine ⟨fun hq => mem_lockedRun_seed R.base R.foot g hq rfl, ?_⟩
  intro p pick q call
  refine ⟨prefixReads p pick q call, ?_⟩
  obtain ⟨base, cur⟩ := table_current loaded (by decide +kernel) hn x
  generalize hd : RetryPrefix.attempt J m s D (2^25) n k fs x = d at next
  cases next with
  | skip _ =>
    have e : Loop.step J m (baseOf s (RetryPrefix.table s x)) (2^25)
        (RetryPrefix.table s x) n fs = .skip _ := hd
    obtain ⟨hs, _⟩ := step_skip_sel _ _ _ _ _ _ _ _ e
    rw [cur, pick] at hs
    cases hs
  | retry _ =>
    have e : Loop.step J m (baseOf s (RetryPrefix.table s x)) (2^25)
        (RetryPrefix.table s x) n fs = .retry _ := hd
    obtain ⟨p', st, hs, hv, hg⟩ := step_retry_run _ _ _ _ _ _ _ _ e
    rw [cur, pick] at hs
    obtain rfl := Option.some.inj hs
    rw [cur, base] at hv
    rw [hg]
    exact fun outside hq => mem_lockedRun_foot R.base R.foot (List.mem_cons_self ..)
      (R.outside_fail n hn x _ st q hv call outside hq)

/-- Preserve the entire observed skip or retry, including the recorded failure stage. -/
theorem move_eq (loaded : Loaded s m) (hn : n < 2^25)
    (prefixReads : PrefixReads J s n fs x (RetryPrefix.table s x))
    (next : RetryPrefix.Next k (RetryPrefix.attempt J m s D (2^25) n k fs x) j g)
    (same : Refresh.Free (lockedRun s R.base R.foot g) n x y) :
    RetryPrefix.attempt J m s D (2^25) n k fs y =
      RetryPrefix.attempt J m s D (2^25) n k fs x := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  exact same.step_run (table_visible len n x) (table_visible len n y)
    (move_covers J R loaded hn prefixReads next) loaded len hn

variable (o : Refresh.Fresh D)

/-- On the comparison run every outside call is locked or will be repainted by `keep`. -/
theorem fresh_covers (hn : n < 2^25)
    (prefixReads : let z := Refresh.refresh (fun _ => lockedRun s R.base R.foot fs) n x o
      PrefixReads J s n fs z (Refresh.prefixHash s n z)) :
    let L := lockedRun s R.base R.foot fs
    let z := Refresh.refresh (fun _ => L) n x o
    Refresh.RunCovers J s n fs z (L ∪ (keep J R fs o.1)ᶜ) (Refresh.prefixHash s n z) := by
  intro L z
  refine ⟨fun hq => Set.mem_union_left _ (mem_lockedRun_seed R.base R.foot fs hq rfl), ?_⟩
  intro p pick q call
  refine ⟨prefixReads p pick q call, ?_⟩
  intro outside hq
  have hd := R.outside_full n hn z p q call outside hq
  have cur : J.select fs o.1 = some p := by
    rw [← Refresh.current (fun _ => L) n x o]
    exact pick
  by_cases locked : (⟨q, hq⟩ : D) ∈ L
  · exact Set.mem_union_left _ locked
  · refine Set.mem_union_right _ ?_
    rintro (mem | away)
    · exact locked mem
    · exact away p cur hd

/-- The selectively repainted attempt produces the comparison decision with this selector. -/
theorem refresh_eq (loaded : Loaded s m) (hn : n < 2^25)
    (prefixReads : let z := Refresh.refresh (fun _ => lockedRun s R.base R.foot fs) n x o
      PrefixReads J s n fs z (Refresh.prefixHash s n z)) :
    RetryPrefix.attempt J m s D (2^25) n k fs (Refresh.refresh (keep J R fs) n x o) =
      Refresh.frame J s n fs (lockedRun s R.base R.foot fs) x o := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  have safe : ∀ a, lockedRun s R.base R.foot fs ⊆ keep J R fs a :=
    fun _ _ hd => Set.mem_union_left _ hd
  exact Refresh.eqFrame_run safe (table_visible len n (Refresh.refresh (keep J R fs) n x o))
    (fresh_covers J R o hn prefixReads) loaded len hn

#print axioms prefixReads_of_visit
#print axioms move_covers
#print axioms move_eq
#print axioms fresh_covers
#print axioms refresh_eq
end
end Uniform2752.GiveUp.SelectorReads
