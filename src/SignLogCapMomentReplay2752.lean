import SignLogCapMomentStageLaws2752
import SignRows2752

/-! # Shared-stratum replay bound (`7.8.6`, `7.8.6.2–9`)

Formalizes `docs/reduction/SignerReplayPrice2752.md` §§2–4:
* **§1 (`7.8.6.2`, `7.8.6.5`, `7.8.6.6`)**: `shared_stratum_witness`, combining
  `SignRows.shared_upper` and `SignRows.shared_unreached` directly on actual prior failures `fs`
  without the 26-count `ReadyPhys` premise: any non-excluded place at stratum `i` has `i < 3`, a
  prior record `f ∈ fs` sharing every stage `k > i` that failed at `≤ i`, and no prior record
  reaching any fresh tail stage `k ≤ i`.
* **§2 (`7.8.6.4`, `7.8.6.7–9`)**: `shared_of_strata_fibers` and `replay_of_strata_fibers`,
  partitioning the shared event across transcript fibers `c : T` and strata `s : Fin 3` (jointly
  across widths via `fiber_shared_le`), applying the hard shared-prefix price plus conditional
  fresh-tail cap `(6 / 5) * Y_s`, and summing over fibers to construct `Price.Replay p t`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Uniform2752.PhysSelect (excluded stratum)
open Uniform2752.SignRows (idx Shares Reached shared_upper shared_unreached)
open Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-! ## 1. Direct prior-failure witness without 26-count `ReadyPhys` (`7.8.6.2`, `7.8.6.5`, `7.8.6.6`) -/

/-- For any non-excluded place `p` at shared stratum `i` of actual prior failures `fs`, we get:
1. `i < 3`,
2. a prior failure `f ∈ fs` with `idx f.2 ≤ i` sharing every upper stage `k > i` (so `f` passed
   every upper stage above `i`), and
3. every fresh tail stage `k ≤ i` is unreached (`¬ Reached fs k p`). -/
theorem shared_stratum_witness {fs : History Place} {p : Place} {i : ℕ}
    (ex : ¬ excluded fs p) (h : stratum fs p = some i) :
    i < 3 ∧
      (∃ f ∈ fs, idx f.2 ≤ i ∧ ∀ k, i < k → Shares k p f.1) ∧
      (∀ k ≤ i, ¬ Reached fs k p) := by
  obtain ⟨hlt, hf⟩ := shared_upper ex h
  exact ⟨hlt, hf, fun k hk => shared_unreached ex h k hk⟩

/-! ## 2. Stratum-summed replay bound (`7.8.6`, `7.8.6.4`, `7.8.6.7–9`) -/

/-- Partition the shared event on a transcript fiber `c` across the three strata `s : Fin 3`,
bounding each stratum by `spent * mass s * cost s` and comparing `∑ s, mass s * cost s ≤ p.shared j`. -/
theorem shared_of_strata_fibers {X T : Type} [Fintype X] [Fintype T]
    (p : Sheet) (t : Trace X) {i : ℕ} {j : Level} (τ : X → T)
    (stratOf : X → Fin 3) (mass cost : Fin 3 → ℝ)
    (h_strat : ∀ c : T, ∀ s : Fin 3,
      (𝔼 x : X, if τ x = c then
        (if t.live i x = some j ∧ t.kind i x = .shared ∧ stratOf x = s
         then quote p t (i + 1) x else 0) else 0) ≤
      (𝔼 x : X, if τ x = c then
        (if t.live i x = some j then spent t i x else 0) else 0) * (mass s * cost s))
    (h_sum : (∑ s : Fin 3, mass s * cost s) ≤ p.shared j) :
    part p t i j .shared ≤ weight t i j * p.shared j := by
  refine expect_le_of_fibers τ _ _ (p.shared j) fun c => ?_
  have hw : 0 ≤ 𝔼 x : X, if τ x = c then
      (if t.live i x = some j then spent t i x else 0) else 0 := by
    refine Finset.expect_nonneg fun x _ => ?_
    split_ifs
    · exact pow_nonneg (zero_le_one.trans (blockRate_one _)) _
    · exact le_rfl
    · exact le_rfl
  have hsplit :
      (𝔼 x : X, if τ x = c then
        (if t.live i x = some j ∧ t.kind i x = .shared then quote p t (i + 1) x else 0) else 0) =
      ∑ s : Fin 3, 𝔼 x : X, if τ x = c then
        (if t.live i x = some j ∧ t.kind i x = .shared ∧ stratOf x = s
         then quote p t (i + 1) x else 0) else 0 := by
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    by_cases hc : τ x = c
    · simp only [if_pos hc]
      by_cases hlive : t.live i x = some j ∧ t.kind i x = .shared
      · simp only [if_pos hlive, hlive, true_and]
        rw [Finset.sum_ite_eq' univ (stratOf x) (fun _ => quote p t (i + 1) x), if_pos (mem_univ _)]
      · simp [hlive]
    · simp [hc]
  calc
    (𝔼 x : X, if τ x = c then
      (if t.live i x = some j ∧ t.kind i x = .shared then quote p t (i + 1) x else 0) else 0)
        = ∑ s : Fin 3, 𝔼 x : X, if τ x = c then
            (if t.live i x = some j ∧ t.kind i x = .shared ∧ stratOf x = s
             then quote p t (i + 1) x else 0) else 0 := hsplit
    _ ≤ ∑ s : Fin 3,
          (𝔼 x : X, if τ x = c then
            (if t.live i x = some j then spent t i x else 0) else 0) * (mass s * cost s) :=
        Finset.sum_le_sum fun s _ => h_strat c s
    _ = (𝔼 x : X, if τ x = c then
          (if t.live i x = some j then spent t i x else 0) else 0) *
          (∑ s : Fin 3, mass s * cost s) := by rw [Finset.mul_sum]
    _ ≤ (𝔼 x : X, if τ x = c then
          (if t.live i x = some j then spent t i x else 0) else 0) * p.shared j :=
        mul_le_mul_of_nonneg_left h_sum hw

/-- Constructs `Price.Replay p t` at all scan steps `i < 2^25` and levels `j : Level` (`7.8.6`). -/
theorem replay_of_strata_fibers {X T : Type} [Fintype X] [Fintype T]
    (p : Sheet) (t : Trace X)
    (τ : ℕ → Level → X → T) (stratOf : ℕ → Level → X → Fin 3)
    (mass cost : ℕ → Level → Fin 3 → ℝ)
    (h_strat : ∀ i, i < 2^25 → ∀ j c s,
      (𝔼 x : X, if τ i j x = c then
        (if t.live i x = some j ∧ t.kind i x = .shared ∧ stratOf i j x = s
         then quote p t (i + 1) x else 0) else 0) ≤
      (𝔼 x : X, if τ i j x = c then
        (if t.live i x = some j then spent t i x else 0) else 0) *
        (mass i j s * cost i j s))
    (h_sum : ∀ i, i < 2^25 → ∀ j, (∑ s : Fin 3, mass i j s * cost i j s) ≤ p.shared j) :
    Replay p t :=
  fun i hi j =>
    shared_of_strata_fibers p t (τ i j) (stratOf i j) (mass i j) (cost i j)
      (h_strat i hi j) (h_sum i hi j)

#print axioms shared_stratum_witness
#print axioms shared_of_strata_fibers
#print axioms replay_of_strata_fibers

end
end Alias29.U2752.LogCap.Price
