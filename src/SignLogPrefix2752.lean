import SignGiveUpCover2752
import Uniform2752SelectorReads

/-! SignLogWeighted2752. Extend the recorded failure history using the
actual selector and the same table. On the successor lock the original
attempt and prefix are both preserved. -/
namespace Uniform2752.GiveUp.Phys.LogPrefix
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
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query}
  {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- Either the digest selects nothing, or it selects a place whose run stops at a stage. -/
theorem next_phys (loaded : Loaded s m) (len : 2^25 ≤ 2^64) {n : ℕ} (hn : n < 2^25)
    (x : RetryPrefix.Env D (2^25)) (fs : History Digest.Place) (k j : ℕ) (g : History Digest.Place)
    (next : RetryPrefix.Next k (RetryPrefix.attempt (jobPhys mark visit) m s D (2^25) n k fs x) j g) :
    (j = k + 1 ∧ g = fs ∧ selectPhys mark fs (x.2 (Refresh.pos (2^25) n)) = none) ∨
    (j = k ∧ ∃ p st, selectPhys mark fs (x.2 (Refresh.pos (2^25) n)) = some p ∧
      evalWithAnswerFn (RetryPrefix.table s x) ((jobPhys mark visit).visit
        (nonce (baseOf s (extend D ∅ x.1)) (2^25) n) (x.2 (Refresh.pos (2^25) n)) p) =
          Sum.inl st ∧ g = (p, st) :: fs) := by
  obtain ⟨base, cur⟩ := table_current (s := s) (m := m) loaded len hn x
  generalize hd : RetryPrefix.attempt (jobPhys mark visit) m s D (2^25) n k fs x = d at next
  cases next with
  | skip _ =>
    left
    have e : Uniform2752.Loop.step (jobPhys mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
        (RetryPrefix.table s x) n fs = .skip _ := hd
    obtain ⟨hs, hg⟩ := step_skip_sel _ _ _ _ _ _ _ _ e
    rw [cur] at hs
    exact ⟨rfl, hg, hs⟩
  | retry _ =>
    right
    have e : Uniform2752.Loop.step (jobPhys mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
        (RetryPrefix.table s x) n fs = .retry _ := hd
    obtain ⟨p, st, hs, hv, hg⟩ := step_retry_run _ _ _ _ _ _ _ _ e
    rw [cur] at hs
    rw [cur, base] at hv
    exact ⟨rfl, p, st, hs, hv, hg⟩

end

section
variable {Out : Type} (s : MachineState) (m : Message) {D : Finset Query}
  (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

theorem established_cons {r : ℕ} {f : Digest.Place × Stage} {older : History Digest.Place}
    {x : RetryPrefix.Env D (2^25)} :
    EstablishedPhys s mark visit r (f :: older) x ↔
      (∃ n' : ℕ, r ≤ n' ∧ n' < 2^25 ∧
        selectPhys mark older (x.2 (Refresh.pos (2^25) n')) = some f.1 ∧
        evalWithAnswerFn (RetryPrefix.table s x)
          ((jobPhys mark visit).visit (nonce (baseOf s (extend D ∅ x.1)) (2^25) n')
            (x.2 (Refresh.pos (2^25) n')) f.1) = Sum.inl f.2) ∧
      EstablishedPhys s mark visit r older x := Iff.rfl

theorem established_mono {r r' : ℕ} (hr : r' ≤ r) :
    ∀ (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      EstablishedPhys s mark visit r fs x → EstablishedPhys s mark visit r' fs x
  | [], _, _ => trivial
  | f :: older, x, h => by
    obtain ⟨⟨n', h1, h2, h3, h4⟩, rest⟩ := (established_cons s mark visit).1 h
    exact (established_cons s mark visit).2 ⟨⟨n', le_trans hr h1, h2, h3, h4⟩, established_mono hr older x rest⟩

theorem ready_start (good : RetryPrefix.Env D (2^25) → Prop) (x : RetryPrefix.Env D (2^25))
    (hx : good x) : ReadyPhys s mark visit good (2^25) 26 [] x :=
  ⟨⟨by simp, le_rfl⟩, trivial, hx⟩

theorem ready_length (good : RetryPrefix.Env D (2^25) → Prop) {n k : ℕ}
    {fs : History Digest.Place} {x : RetryPrefix.Env D (2^25)}
    (hr : ReadyPhys s mark visit good (n+1) (k+1) fs x) : fs.length < 26 := by
  have := hr.1.1
  omega

theorem ready_next (loaded : Loaded s m) (good : RetryPrefix.Env D (2^25) → Prop)
    {n k : ℕ} {fs : History Digest.Place} {x : RetryPrefix.Env D (2^25)}
    (hr : ReadyPhys s mark visit good (n+1) (k+1) fs x) {j : ℕ} {g : History Digest.Place}
    (next : RetryPrefix.Next k (RetryPrefix.attempt (jobPhys mark visit) m s D (2^25) n k fs x) j g) :
    ReadyPhys s mark visit good n j g x := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  have hn : n < 2^25 := by have := hr.1.2; omega
  rcases next_phys (s := s) (m := m) (mark := mark) (visit := visit) loaded len hn x fs k j g next
    with ⟨hj, hg, _⟩ | ⟨hj, p, st, hsel, hev, hg⟩
  · subst hj
    subst hg
    exact ⟨⟨hr.1.1, by omega⟩, established_mono s mark visit (by omega) _ x hr.2.1, hr.2.2⟩
  · subst hj
    subst hg
    refine ⟨⟨by simp only [List.length_cons]; have := hr.1.1; omega, by omega⟩, ?_, hr.2.2⟩
    exact (established_cons s mark visit).2 ⟨⟨n, le_rfl, hn, hsel, hev⟩, established_mono s mark visit (by omega) _ x hr.2.1⟩

end

variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query}
  {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool}

def access (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (lost : OracleComp HashSpec Bool) (base : Set D) (foot : Digest.Place → Stage → Set D) :
    RetryPrefix.Access (History Digest.Place) (RetryPrefix.Env D (2^25)) where
  ready := ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
  free := fun n _ fs x y => Refresh.Free (lockedRun s base foot fs) n x y

theorem moves (R : TableReach (D := D) s visit) (loaded : Loaded s m)
    (reads : ∀ h, evalWithAnswerFn h lost = false → Loop.VisitReads (jobPhys mark visit) s (2^25) h) :
    (access s mark visit lost R.base R.foot).Moves
      (RetryPrefix.attempt (jobPhys mark visit) m s D (2^25)) (2^25) 26 := by
  intro n hn k _ fs x hr j g next
  have ready : ReadyPhys s mark visit
      (fun z => evalWithAnswerFn (extend D ∅ z.1) lost = false) (n+1) (k+1) fs x := hr
  refine ⟨ready_next s m mark visit loaded _ ready next, fun y same => ?_⟩
  have same' : Refresh.Free (lockedRun s R.base R.foot g) n x y := same
  have grown : lockedRun s R.base R.foot fs ⊆ lockedRun s R.base R.foot g := by
    rcases next_phys loaded (by decide +kernel) hn x fs k j g next with
      ⟨_, rfl, _⟩ | ⟨_, p, st, _, _, rfl⟩
    · exact Set.Subset.rfl
    intro d hd
    rcases (Set.mem_union _ _ _).1 hd with h | ⟨f, hf, hd'⟩
    · exact Set.mem_union_left _ h
    · exact mem_lockedRun_foot R.base R.foot (List.mem_cons_of_mem _ hf) hd'
  exact ⟨Refresh.Free.previous same' grown, SelectorReads.move_eq (jobPhys mark visit) R loaded hn
    (SelectorReads.prefixReads_of_visit _ hn (reads _ ready.2.2) _) next same'⟩

#print axioms next_phys
#print axioms established_cons
#print axioms established_mono
#print axioms ready_start
#print axioms ready_length
#print axioms ready_next
#print axioms moves
end
end Uniform2752.GiveUp.Phys.LogPrefix
