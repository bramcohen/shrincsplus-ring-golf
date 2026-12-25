import Uniform2752GiveUpReady
import Uniform2752PaidFacts2Ends
import PaidPrefixPrices

/-! Section 3.3. `ready_tape` for `candidate_strong`, and `paid` as far as main gives it.

ORIENTATION (checked against main). `Refresh.pos N n' = N - (n'+1)`. `ready n` is read at the
attempts `n' >= n` (`Established n` quantifies `n <= n' < 2^25`), so it reads tape cell
`pos n' = 2^25 - (n'+1) < 2^25 - n`. This matches the agreement window `i < 2^25 - n` of
`PaidFacts2.ready_tape` (and the use in `PaidFacts2.moves`, which applies it at `n+1`). The
statement is TRUE but not by `Refresh.pos` alone: `Established` also evaluates the run of the visit
at `RetryPrefix.table s x`, and that table shows the WHOLE tape (`restore`). So the proof needs
`Gate.family` (through `family_part_gate`): a run of attempt `n'` reads message-family cells only
at indices `< 2^25 - n' <= 2^25 - n`. Hence `ready_tape` needs the gate `G` and `Loaded s m`
(both already arguments of `candidate_strong`); the statement itself is unchanged.
`good x` reads `x.1` only, so it is unchanged.

`paid`: `paid_of_rates` reduces it to the joint (salt answer, outside refresh) draw, by
`Access.resample` with the refresh `paint (cj.keep st.1 b) g u` (mean: `paintMean`; free:
`paintFree` + `cj.safe`; both proved) and `history_step` on the joint loop. What remains are three
hypotheses (cost quotes, skip mass, retry mass at the refreshed table), see the docstring. -/
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg

section Tape
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool} {base : Set D} {foot : Digest.Place → Stage → Set D}

/-- `Established n` at `(g, w)` is `Established n` at `(g, w')` when the tapes agree below
`2^25 - n`. Uses the gate (`family_part_gate`) for the table's view of the future tape. -/
theorem established_tape (G : Gate s mark visit lost base foot) (loaded : Loaded s m) (n : ℕ)
    (g : D → BitVec 256) (w w' : Fin (2^25) → BitVec 256)
    (agree : ∀ i : Fin (2^25), i.val < 2^25 - n → w i = w' i)
    (gx : evalWithAnswerFn (extend D ∅ g) lost = false) :
    ∀ fs : History Digest.Place, Established s mark visit n fs (g, w) →
      Established s mark visit n fs (g, w') := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  intro fs
  induction fs with
  | nil => intro _; trivial
  | cons f older ih =>
    intro h
    obtain ⟨⟨n', h1, h2, h3, h4⟩, rest⟩ := (established_cons s mark visit).1 h
    have hpos : w' (Refresh.pos (2^25) n') = w (Refresh.pos (2^25) n') :=
      (agree _ (by simp only [Refresh.pos]; omega)).symm
    refine (established_cons s mark visit).2 ⟨⟨n', h1, h2, ?_, ?_⟩, ih rest⟩
    · change Digest.select mark older (w' (Refresh.pos (2^25) n')) = some f.1
      rw [hpos]; exact h3
    · change evalWithAnswerFn (RetryPrefix.table s (g, w'))
        ((job mark visit).visit (nonce (baseOf s (extend D ∅ g)) (2^25) n')
          (w' (Refresh.pos (2^25) n')) f.1) = Sum.inl f.2
      rw [hpos]
      have key := Uniform2752.Asked.eval_on_calls (RetryPrefix.table s (g, w))
        (RetryPrefix.table s (g, w'))
        ((job mark visit).visit (nonce (baseOf s (extend D ∅ g)) (2^25) n')
          (w (Refresh.pos (2^25) n')) f.1) (by
        intro q hq
        by_cases hm : q ∈ Set.range (message s)
        · obtain ⟨i, hi, e⟩ := family_part_gate G loaded len h2 (g, w) gx hq hm
          have v1 := (table_visible (s := s) (D := D) len n' (g, w)).salt i hi
          have v2 := (table_visible (s := s) (D := D) len n' (g, w')).salt i hi
          rw [e]
          exact v2.trans ((agree i (by omega)).symm.trans v1.symm)
        · unfold RetryPrefix.table
          rw [RetryPrefix.restore_outside len s _ _ hm, RetryPrefix.restore_outside len s _ _ hm])
      rw [key]; exact h4

/-- `ReadyStrong` ignores tape cells `i >= 2^25 - n`. -/
theorem readyStrong_tape (G : Gate s mark visit lost base foot) (loaded : Loaded s m) (n k : ℕ)
    (fs : History Digest.Place) (g : D → BitVec 256) (w w' : Fin (2^25) → BitVec 256)
    (agree : ∀ i : Fin (2^25), i.val < 2^25 - n → w i = w' i)
    (hr : ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      n k fs (g, w)) :
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      n k fs (g, w') :=
  ⟨hr.1, established_tape G loaded n g w w' agree hr.2.2 fs hr.2.1, hr.2.2⟩

/-- (a) `PaidFacts2.ready_tape` for `candidate_strong`, exactly the field's statement. -/
theorem candidate_ready_tape (R : RunReach (D := D) s visit)
    (G : Gate s mark visit lost R.base R.foot) (loaded : Loaded s m) :
    ∀ n k fs (g : D → BitVec 256) (w w' : Fin (2^25) → BitVec 256),
      (∀ i : Fin (2^25), i.val < 2^25 - n → w i = w' i) →
      (candidate_strong R G loaded).ready n k fs (g, w) →
        (candidate_strong R G loaded).ready n k fs (g, w') := by
  intro n k fs g w w' agree hr
  exact readyStrong_tape G loaded n k fs g w w' agree hr

/-- `PaidFacts2` for `candidate_strong` from the one remaining field, `paid`. -/
theorem paidFacts2_candidate (R : RunReach (D := D) s visit)
    (G : Gate s mark visit lost R.base R.foot) (loaded : Loaded s m) (T : Tariff) (slots : ℕ)
    (paid : (access2 (candidate_strong R G loaded)).Paid (loopAt T mark visit m s D)
      (histV slots)) :
    PaidFacts2 (candidate_strong R G loaded) T (histV slots) :=
  paidFacts2_of (candidate_strong R G loaded) T slots (candidate_ready_tape R G loaded) paid

end Tape

section PaidPart
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- The refresh used for pricing: the salt answer `b` of the visit chooses the kept coordinates,
all others are repainted by the fresh table `u`. The tape in the state is untouched. -/
def refreshG (cj : RunJob s m D mark visit) :
    ℕ → ℕ → St → BitVec 256 → (D → BitVec 256) → (D → BitVec 256) → (D → BitVec 256) :=
  fun _ _ st b g u => Refresh.paint (cj.keep st.1 b) g u

open Alias29.SignRetry.PaidLoop.Allowance (nonSkip retryCap strictOffers) in
/-- (b) `paid` for `histV slots` (`slots >= 26`). PROVED here: the refresh law (mean, free) and the
step from the joint draw (`history_step`, `Access.resample`). HYPOTHESES (the joint draw is the
salt answer together with the outside repaint, priced at the repainted table):
* `cost`: the three conditional quotes (`Prices`: skip one block, issue `strictOffers * r^3021005`,
  retry `r^2500000`); needs the program's per-visit block counts (image);
* `skip`: skip mass `<= 1 - nonSkip slots (k+1)`; main has the digest floor `1.23456e-5` for the
  non-first slot (DigestRates) but `rates_run` states only `1/120000`; the first-slot value
  `13204647/10^12` and the link to `Digest.non_skip` at the repainted table are not stated;
* `retry`: retry mass `<= retryCap slots (k+1)` (`2.41e-11`..`2.58e-11`): not on main (item 10),
  `rates_run` gives only `1/10^10`. -/
theorem paid_of_rates (cj : RunJob s m D mark visit) (T : Tariff) (slots : ℕ)
    (hslots : 26 ≤ slots)
    (cost : ∀ n k (st : St) (g : D → BitVec 256), (access2 cj).ready (n+1) (k+1) st g →
      (Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).Prices
        n k st ((strictOffers : ℝ) * blockRate BUDGET_SIGN ^ 3021005)
        (blockRate BUDGET_SIGN ^ 2500000))
    (skip : ∀ n k (st : St) (g : D → BitVec 256), (access2 cj).ready (n+1) (k+1) st g →
      (𝔼 z : BitVec 256 × (D → BitVec 256), (skipped
        ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).visit
          n k st z) : ℝ)) ≤ 1 - nonSkip slots (k+1))
    (retry : ∀ n k (st : St) (g : D → BitVec 256), (access2 cj).ready (n+1) (k+1) st g →
      (𝔼 z : BitVec 256 × (D → BitVec 256), (retried
        ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).visit
          n k st z) : ℝ)) ≤ retryCap slots (k+1)) :
    (access2 cj).Paid (loopAt T mark visit m s D) (histV slots) := by
  refine Alias29.SignRetry.PaidLoop.Access.resample (access2 cj) (loopAt T mark visit m s D)
    (histV slots) (refreshG cj) ?_ ?_ ?_
  · intro n k st b G
    exact Refresh.paintMean (cj.keep st.1 b) G
  · intro n k st g _ b u
    exact ⟨(Refresh.paintFree (cj.keep st.1 b) g u).mono (cj.safe st.1 b), fun _ _ => rfl⟩
  · intro n k st g hready
    have hk : k < slots := by have := hready.2.1; omega
    have step := Alias29.SignRetry.PaidLoop.Allowance.history_step (slots := slots) hk
      (cost n k st g hready) (skip n k st g hready) (retry n k st g hready)
    rw [Alias29.SignRetry.PaidLoop.stepPrice, ← Finset.univ_product_univ,
      Finset.expect_product] at step
    exact step

end PaidPart

#print axioms established_tape
#print axioms readyStrong_tape
#print axioms candidate_ready_tape
#print axioms paidFacts2_candidate
#print axioms paid_of_rates
end
end Uniform2752.GiveUp
