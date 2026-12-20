import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
/-!
# Ordered assignments with fresh and reused names (CH24 / CH22 link)

The small-load argument (`Uniform2754ChainRimPostLagGapOwnership.md`, "For a
width class with m selected names and l reused, the coefficient is
N^(m−l)·P^l/((m−l)! l!)") prices an ordered assignment of `m` roles to names:
a fresh name (one of `N` sites) costs 1, a reused name `a` pays its return fee
`fee a`, with joint return fee `P ≥ ∑ fee`. `Uniform2754WorkerAssign.coeff`
(CH22) is that coefficient; here the counting side is proved: the total
weight of all ordered injective assignments with exactly `l` reused names is
at most `m.choose l * N^(m-l) * P^l = m! * coeff N P m l`, and over all `l`
at most `(N+P)^m = m! * total N P m`. Mathlib only.
-/
namespace Uniform2754.WorkerAssignCount
open Finset

variable {α : Type*} [DecidableEq α] {m : ℕ}

/-- Weight of an assignment: reused names (in `R`) pay their fee, fresh ones pay 1. -/
def weight (R : Finset α) (fee : α → ℚ) (f : Fin m → α) : ℚ :=
  ∏ i, if f i ∈ R then fee (f i) else 1

/-- The positions sent to reused names. -/
def reused (R : Finset α) (f : Fin m → α) : Finset (Fin m) := univ.filter fun i => f i ∈ R

/-- Assignments of the `m` roles to the names `F ∪ R`. -/
def assignments (F R : Finset α) (m : ℕ) : Finset (Fin m → α) :=
  Fintype.piFinset fun _ => F ∪ R

theorem weight_nonneg (R : Finset α) {fee : α → ℚ} (hfee : ∀ a, 0 ≤ fee a) (f : Fin m → α) :
    0 ≤ weight R fee f :=
  prod_nonneg fun i _ => by split <;> [exact hfee _; exact zero_le_one]

/-- Pattern sum: over all assignments sending exactly the positions of `S` into `R`
and the rest into `F`, the weights sum to `|F|^(m-|S|) * (∑ fee)^|S|`. -/
theorem sum_pattern (F R : Finset α) (fee : α → ℚ) (S : Finset (Fin m)) :
    ∑ f ∈ Fintype.piFinset (fun i => if i ∈ S then R else F),
        ∏ i, (if i ∈ S then fee (f i) else 1) =
      (F.card : ℚ) ^ (m - S.card) * (∑ a ∈ R, fee a) ^ S.card := by
  rw [show (∑ f ∈ Fintype.piFinset (fun i => if i ∈ S then R else F),
        ∏ i, (if i ∈ S then fee (f i) else (1:ℚ))) =
      ∏ i, ∑ a ∈ (if i ∈ S then R else F), (if i ∈ S then fee a else (1:ℚ)) from
    (Finset.prod_univ_sum (fun i => if i ∈ S then R else F)
      (fun i a => if i ∈ S then fee a else (1:ℚ))).symm]
  have : ∀ i : Fin m, (∑ a ∈ (if i ∈ S then R else F), if i ∈ S then fee a else (1:ℚ)) =
      if i ∈ S then ∑ a ∈ R, fee a else (F.card : ℚ) := by
    intro i; split <;> simp
  simp only [this]
  rw [prod_ite, prod_const, prod_const]
  simp only [filter_mem_eq_inter, univ_inter]
  rw [show (univ.filter fun x : Fin m => x ∉ S) = Sᶜ from by ext; simp,
    card_compl, Fintype.card_fin, mul_comm]

theorem reused_pattern {F R : Finset α} (hdisj : Disjoint F R) {f : Fin m → α}
    (hf : f ∈ assignments F R m) :
    f ∈ Fintype.piFinset (fun i => if i ∈ reused R f then R else F) := by
  rw [Fintype.mem_piFinset]
  intro i
  have := Fintype.mem_piFinset.mp hf i
  by_cases h : f i ∈ R
  · simp [reused, h]
  · simp only [reused, mem_filter, mem_univ, true_and, h, if_false]
    exact (mem_union.mp this).resolve_right h

theorem weight_eq_pattern (R : Finset α) (fee : α → ℚ) (f : Fin m → α) :
    weight R fee f = ∏ i, (if i ∈ reused R f then fee (f i) else 1) := by
  unfold weight reused
  refine prod_congr rfl fun i _ => ?_
  simp

/-- Exactly `l` reused names: total weight at most `m.choose l * |F|^(m-l) * (∑ fee)^l`. -/
theorem sum_reused_le (F R : Finset α) (hdisj : Disjoint F R) (fee : α → ℚ)
    (hfee : ∀ a, 0 ≤ fee a) (l : ℕ) :
    ∑ f ∈ (assignments F R m).filter (fun f => (reused R f).card = l), weight R fee f ≤
      (m.choose l : ℚ) * (F.card : ℚ) ^ (m - l) * (∑ a ∈ R, fee a) ^ l := by
  classical
  -- fibre over the reused pattern
  rw [← sum_fiberwise_of_maps_to (g := reused R) (t := powersetCard l (univ : Finset (Fin m)))
      (fun f hf => by
        rw [mem_powersetCard]; exact ⟨subset_univ _, (mem_filter.mp hf).2⟩)]
  have each : ∀ S ∈ powersetCard l (univ : Finset (Fin m)),
      ∑ f ∈ ((assignments F R m).filter (fun f => (reused R f).card = l)).filter
          (fun f => reused R f = S), weight R fee f ≤
        (F.card : ℚ) ^ (m - l) * (∑ a ∈ R, fee a) ^ l := by
    intro S hS
    have hSl : S.card = l := (mem_powersetCard.mp hS).2
    calc ∑ f ∈ ((assignments F R m).filter (fun f => (reused R f).card = l)).filter
            (fun f => reused R f = S), weight R fee f
        = ∑ f ∈ ((assignments F R m).filter (fun f => (reused R f).card = l)).filter
            (fun f => reused R f = S), ∏ i, (if i ∈ S then fee (f i) else 1) :=
          sum_congr rfl fun f hf => by rw [weight_eq_pattern, (mem_filter.mp hf).2]
      _ ≤ ∑ f ∈ Fintype.piFinset (fun i => if i ∈ S then R else F),
            ∏ i, (if i ∈ S then fee (f i) else 1) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro f hf
            obtain ⟨hf, e⟩ := mem_filter.mp hf
            have := reused_pattern hdisj (mem_filter.mp hf).1
            rwa [e] at this
          · intro f _ _
            exact prod_nonneg fun i _ => by split <;> [exact hfee _; exact zero_le_one]
      _ = (F.card : ℚ) ^ (m - l) * (∑ a ∈ R, fee a) ^ l := by rw [sum_pattern, hSl]
  calc _ ≤ ∑ _S ∈ powersetCard l (univ : Finset (Fin m)),
          (F.card : ℚ) ^ (m - l) * (∑ a ∈ R, fee a) ^ l := sum_le_sum each
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- All assignments: total weight at most `(|F| + ∑ fee)^m`. -/
theorem sum_weight_le (F R : Finset α) (hdisj : Disjoint F R) (fee : α → ℚ) :
    ∑ f ∈ assignments F R m, weight R fee f = ((F.card : ℚ) + ∑ a ∈ R, fee a) ^ m := by
  unfold assignments weight
  rw [show (∑ f ∈ Fintype.piFinset (fun _ : Fin m => F ∪ R),
        ∏ i, (if f i ∈ R then fee (f i) else (1:ℚ))) =
      ∏ _i : Fin m, ∑ a ∈ F ∪ R, (if a ∈ R then fee a else (1:ℚ)) from
    (Finset.prod_univ_sum (fun _ : Fin m => F ∪ R)
      (fun _ a => if a ∈ R then fee a else (1:ℚ))).symm]
  have : (∑ a ∈ F ∪ R, if a ∈ R then fee a else (1:ℚ)) =
      (F.card : ℚ) + ∑ a ∈ R, fee a := by
    rw [sum_union hdisj, sum_ite_of_false (fun a ha => disjoint_left.mp hdisj ha),
      sum_ite_of_true (fun _ ha => ha)]
    simp
  rw [prod_const, this, card_univ, Fintype.card_fin]

/-- The injective assignments are a subset, so the same bounds hold for them with
`N ≥ |F|` sites and joint return fee `P ≥ ∑ fee`. -/
theorem injective_reused_le (F R : Finset α) (hdisj : Disjoint F R) (fee : α → ℚ)
    (hfee : ∀ a, 0 ≤ fee a) {N P : ℚ} (hN : (F.card : ℚ) ≤ N) (hP : ∑ a ∈ R, fee a ≤ P)
    (hP0 : 0 ≤ ∑ a ∈ R, fee a) (l : ℕ) :
    ∑ f ∈ ((assignments F R m).filter (fun f => (reused R f).card = l)).filter
        Function.Injective, weight R fee f ≤ (m.choose l : ℚ) * N ^ (m - l) * P ^ l := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun f _ _ => weight_nonneg R hfee f)).trans ((sum_reused_le F R hdisj fee hfee l).trans ?_)
  have h0 : (0:ℚ) ≤ F.card := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := h0.trans hN
  gcongr

theorem injective_total_le (F R : Finset α) (hdisj : Disjoint F R) (fee : α → ℚ)
    (hfee : ∀ a, 0 ≤ fee a) {N P : ℚ} (hN : (F.card : ℚ) ≤ N) (hP : ∑ a ∈ R, fee a ≤ P)
    (hP0 : 0 ≤ ∑ a ∈ R, fee a) :
    ∑ f ∈ (assignments F R m).filter Function.Injective, weight R fee f ≤ (N + P) ^ m := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun f _ _ => weight_nonneg R hfee f)).trans ?_
  rw [sum_weight_le F R hdisj fee]
  have h0 : (0:ℚ) ≤ F.card := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := h0.trans hN
  gcongr

#print axioms injective_reused_le
#print axioms injective_total_le
end Uniform2754.WorkerAssignCount
