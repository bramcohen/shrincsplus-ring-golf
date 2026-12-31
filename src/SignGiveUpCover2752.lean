import Uniform2752PhysJob
import SignRows2752
import PaidRetry2752
import Uniform2752FreshVisitAvg2
import Uniform2752PaidBridge

/-!
The give-up row cover restated for the 2,752 visit (`docs/reduction/SignerGiveUpCover2752.md`).

Definitions:

* `selectPhys mark fs a := (pick mark a).filter (¬ PhysSelect.excluded fs ·)`, the redesign's
  selection, and `jobPhys`, the loop job using it.
* `EstablishedPhys`, `ReadyPhys`: `Established` and `ReadyStrong` of `Uniform2752GiveUpReady` with
  `selectPhys` in place of `Digest.select`.
* `footPhys C R p st = C ∪ ⋃_{idx st ≤ k ≤ 3} R k p` (the reached regions) and `fullPhys`. The lock
  is main's `lockedRun s C footPhys fs`: base `C`, the seed, the reached regions of every record.
* `RowsCover2752`: at `ReadyPhys`, a selected place's retries on the comparison frame are covered
  by one `FreshRetry.Visit`. It has no disjointness premise. It is a definition, not proved here.

Proved (the structural content of §2 of the note, from Lemma B of `SignRows2752`):

* `tail_unlocked`: under `RegionsApart` (regions at distinct stage addresses are disjoint), with
  `C` and the seed outside the regions, every region of a selected place at a stage `k ≤` its
  stratum (all four for a fresh place) misses the lock.
* `upper_locked`: under `RegionsAddr` (a region depends only on its address), at stratum `i` one
  record failed at a stage `≤ i` and its foot contains every region of `p` above `i`.
-/
set_option autoImplicit false

namespace Uniform2752.GiveUp
namespace Phys
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf)
open Uniform2752.SignRows (idx Shares fresh_unshared shared_tail shared_upper)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
attribute [local irreducible] footprint seed message index stream

section
variable {Out : Type} (s : MachineState) {D : Finset Query} (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- `Established` with the redesign's selection. -/
def EstablishedPhys (r : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)) : Prop :=
  match fs with
  | [] => True
  | f :: older =>
    (∃ n' : ℕ, r ≤ n' ∧ n' < 2^25 ∧
      selectPhys mark older (x.2 (Refresh.pos (2^25) n')) = some f.1 ∧
      evalWithAnswerFn (RetryPrefix.table s x)
        ((jobPhys mark visit).visit (nonce (baseOf s (extend D ∅ x.1)) (2^25) n')
          (x.2 (Refresh.pos (2^25) n')) f.1) = Sum.inl f.2) ∧
    EstablishedPhys r older x

/-- `ReadyStrong` with the redesign's selection. -/
def ReadyPhys (good : RetryPrefix.Env D (2^25) → Prop) (n k : ℕ) (fs : History Digest.Place)
    (x : RetryPrefix.Env D (2^25)) : Prop :=
  (fs.length + k = 26 ∧ n ≤ 2^25) ∧ EstablishedPhys s mark visit n fs x ∧ good x

/-- The reached regions of a record failing at `st`, with the common data. -/
def footPhys (C : Set D) (R : ℕ → Digest.Place → Set D) (p : Digest.Place) (st : Stage) : Set D :=
  C ∪ {d | ∃ k, idx st ≤ k ∧ k ≤ 3 ∧ d ∈ R k p}

def fullPhys (C : Set D) (R : ℕ → Digest.Place → Set D) (p : Digest.Place) : Set D :=
  C ∪ {d | ∃ k, k ≤ 3 ∧ d ∈ R k p}

theorem foot_full (C : Set D) (R : ℕ → Digest.Place → Set D) (p : Digest.Place) (st : Stage) :
    footPhys C R p st ⊆ fullPhys C R p := by
  rintro d (h | ⟨k, _, hk, hd⟩)
  · exact .inl h
  · exact .inr ⟨k, hk, hd⟩

/-- **RowsCover2752** (statement): at a ready table, the retries of a selected place on the
comparison frame, with the reached-region lock, are covered by one `FreshRetry.Visit`. -/
def RowsCover2752 (lost : OracleComp HashSpec Bool) (C : Set D) (R : ℕ → Digest.Place → Set D) :
    Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (jobPhys mark visit) s n fs
          (lockedRun s C (footPhys C R) fs) x (a, w)) = 1 → v.fails w
end

/-! ### The structural content of the restatement -/

section
variable {D : Finset Query}

/-- Regions at different stage addresses are disjoint (image fact (I3)). -/
def RegionsApart (R : ℕ → Digest.Place → Set D) : Prop :=
  ∀ k k' p q d, d ∈ R k p → d ∈ R k' q → k = k' ∧ Shares k p q

/-- A region depends only on its stage address. -/
def RegionsAddr (R : ℕ → Digest.Place → Set D) : Prop :=
  ∀ k p q, Shares k p q → R k p = R k q

/-- **The fresh tail misses the lock.** -/
theorem tail_unlocked (s : MachineState) {C : Set D} {R : ℕ → Digest.Place → Set D}
    (apart : RegionsApart R) (hC : ∀ k p, Disjoint (R k p) C)
    (hseed : ∀ k p d, d ∈ R k p → d.val ≠ seed s)
    {mark : Digest.Mark} {fs : History Digest.Place} {a : BitVec 256} {p : Digest.Place}
    (sel : selectPhys mark fs a = some p) {k : ℕ}
    (tail : ∀ i, Uniform2752.PhysSelect.stratum fs p = some i → k ≤ i) :
    Disjoint (R k p) (lockedRun s C (footPhys C R) fs) := by
  have ex := (selectPhys_some sel).2
  refine Set.disjoint_left.2 fun d hd hl => ?_
  unfold lockedRun at hl
  rcases hl with (hl | hl) | ⟨f, hf, hl⟩
  · exact Set.disjoint_left.1 (hC k p) hd hl
  · exact hseed k p d hd hl
  · rcases hl with hl | ⟨k', _, _, hd'⟩
    · exact Set.disjoint_left.1 (hC k p) hd hl
    · obtain ⟨rfl, sh⟩ := apart k k' p f.1 d hd hd'
      cases st : Uniform2752.PhysSelect.stratum fs p with
      | none => exact fresh_unshared st k f hf sh
      | some i => exact shared_tail ex st k (tail i st) f hf sh

/-- **The replayed stages are locked, by a record that passed them.** -/
theorem upper_locked {C : Set D} {R : ℕ → Digest.Place → Set D} (addr : RegionsAddr R)
    {fs : History Digest.Place} {p : Digest.Place} {i : ℕ}
    (ex : ¬ Uniform2752.PhysSelect.excluded fs p)
    (st : Uniform2752.PhysSelect.stratum fs p = some i) :
    i < 3 ∧ ∃ f ∈ fs, idx f.2 ≤ i ∧
      ∀ k, i < k → k ≤ 3 → R k p ⊆ footPhys C R f.1 f.2 := by
  obtain ⟨lt, f, hf, le, sh⟩ := shared_upper ex st
  refine ⟨lt, f, hf, le, fun k hk hk3 d hd => .inr ⟨k, by omega, hk3, ?_⟩⟩
  rw [← addr k p f.1 (sh k hk)]
  exact hd
end

#print axioms selectPhys_some
#print axioms tail_unlocked
#print axioms upper_locked

end
end Phys
end Uniform2752.GiveUp
