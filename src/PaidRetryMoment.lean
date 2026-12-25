import HonestRetryTape
import HonestCostTransfer

/-! Section 3.3. Price the finite retry tape from local inequalities.
The current draw determines the charge, the decision and the next state.
Only the unused suffix has to be fresh. -/

open ShrincsGolf OracleComp Alias29.Contest
open scoped BigOperators
set_option autoImplicit false

namespace Alias29.SignRetry

/-- As in `Visit`, the two natural numbers are the counters after subtracting
one. Include the cost of issuing or failing in the charge for that draw. -/
structure PaidLoop (S A : Type) where
  visit : Visit S A
  charge : Nat → Nat → S → A → Nat
  start : S
  setup : Nat

namespace PaidLoop
variable {S A : Type} (p : PaidLoop S A)

/-- Blocks spent after setup. A skip keeps the slot, a retry spends it.
All three outcomes pay for the current visit, including the last one. -/
def blocks : (n : Nat) → Nat → S → (Fin n → A) → Nat
  | 0, _, _, _ => 0
  | _+1, 0, _, _ => 0
  | n+1, k+1, s, tape =>
    p.charge n k s (tape 0) +
      match p.visit n k s (tape 0) with
      | .issue => 0
      | .skip t => blocks n (k+1) t (fun i => tape i.succ)
      | .retry t => blocks n k t (fun i => tape i.succ)

/-- Multiply the price of the current visit by the continuation bound.
The multiplier is one when no later visit is needed. -/
def continuation (V : Nat → Nat → S → ℝ) (n k : Nat) : Decision S → ℝ
  | .issue => 1
  | .skip t => V n (k+1) t
  | .retry t => V n k t

variable [Fintype A] [Nonempty A]
noncomputable def moment (n k : Nat) (s : S) : ℝ :=
  𝔼 tape, blockRate BUDGET_SIGN ^ p.blocks n k s tape

noncomputable def stepPrice (V : Nat → Nat → S → ℝ) (n k : Nat) (s : S) : ℝ :=
  𝔼 a, blockRate BUDGET_SIGN ^ p.charge n k s a * continuation V n k (p.visit n k s a)

theorem split_moment (n k : Nat) (s : S) :
    p.moment (n+1) (k+1) s = p.stepPrice p.moment n k s := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  let f (tape : Fin (n+1) → A) := blockRate BUDGET_SIGN ^ p.blocks (n+1) (k+1) s tape
  have eq := Fintype.expect_equiv e (f ∘ e) f (fun _ => rfl)
  change (𝔼 tape, f tape) = _
  rw [← eq, ← Finset.univ_product_univ, Finset.expect_product, stepPrice]
  apply Finset.expect_congr rfl
  intro a _
  simp only [Function.comp_apply, f, blocks, e, Fin.consEquiv, Equiv.coe_fn_mk,
    Fin.cons_zero, Fin.cons_succ, pow_add, ← Finset.mul_expect]
  cases p.visit n k s a <;> simp [continuation, moment]

/-- Check one fresh draw on the invariant. There is no restriction on the
correlation between its price and the resulting continuation. -/
structure Bound (fuel slots : Nat) (safe : S → Prop) (V : Nat → Nat → S → ℝ) : Prop where
  init : safe p.start
  empty : ∀ k ≤ slots, ∀ s, safe s → 1 ≤ V 0 k s
  stop : ∀ n ≤ fuel, ∀ s, safe s → 1 ≤ V n 0 s
  next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ a,
    match p.visit n k s a with
    | .issue => True
    | .skip t | .retry t => safe t
  step : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → p.stepPrice V n k s ≤ V (n+1) (k+1) s

/-- A local price may need the history length and the two counters to
agree. At a stop we check only the unit price of the empty suffix. -/
structure Indexed (live : Nat → Nat → S → Prop) (V : Nat → Nat → S → ℝ) : Prop where
  empty : ∀ k s, live 0 k s → 1 ≤ V 0 k s
  stop : ∀ n s, live n 0 s → 1 ≤ V n 0 s
  next : ∀ n k s, live (n+1) (k+1) s → ∀ a,
    match p.visit n k s a with
    | .issue => True
    | .skip t => live n (k+1) t
    | .retry t => live n k t
  step : ∀ n k s, live (n+1) (k+1) s → p.stepPrice V n k s ≤ V (n+1) (k+1) s

variable {p : PaidLoop S A} {fuel slots : Nat} {safe : S → Prop} {V : Nat → Nat → S → ℝ}
  {live : Nat → Nat → S → Prop}

theorem Indexed.le (b : p.Indexed live V) (n k : Nat) (s : S) (hs : live n k s) :
    p.moment n k s ≤ V n k s := by
  induction n generalizing k s with
  | zero => simpa [moment, blocks] using b.empty k s hs
  | succ n ih =>
    cases k with
    | zero => simpa [moment, blocks] using b.stop _ s hs
    | succ k =>
      rw [split_moment]
      refine le_trans ?_ (b.step n k s hs)
      apply Finset.expect_le_expect
      intro a _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans (blockRate_one _)) _)
      have next := b.next n k s hs a
      cases h : p.visit n k s a with
      | issue => exact le_rfl
      | skip t =>
        rw [h] at next
        exact ih (k+1) t next
      | retry t =>
        rw [h] at next
        exact ih k t next

omit [Nonempty A] in
theorem Bound.indexed (b : p.Bound fuel slots safe V) :
    p.Indexed (fun n k s => n ≤ fuel ∧ k ≤ slots ∧ safe s) V where
  empty k s hs := b.empty k hs.2.1 s hs.2.2
  stop n s hs := b.stop n hs.1 s hs.2.2
  step n k s hs := b.step n hs.1 k hs.2.1 s hs.2.2
  next n k s hs a := by
    obtain ⟨hn,hk,hs⟩ := hs
    have h := b.next n hn k hk s hs a
    cases e : p.visit n k s a <;> rw [e] at h
    · trivial
    · exact ⟨by omega, hk, h⟩
    · exact ⟨by omega, by omega, h⟩

theorem Bound.le (b : p.Bound fuel slots safe V) (n k : Nat)
    (hn : n ≤ fuel) (hk : k ≤ slots) (s : S) (hs : safe s) :
    p.moment n k s ≤ V n k s :=
  b.indexed.le n k s ⟨hn,hk,hs⟩

/-- Use exact continuation moments below the starting fuel. No visit
can return to the starting fuel, so raising the entry price cannot
increase the cost of any one-step test. -/
noncomputable def entryPrice (p : PaidLoop S A) (fuel : Nat) (cap : ℝ)
    (n k : Nat) (s : S) :=
  if n = fuel then max (p.moment n k s) cap else p.moment n k s

theorem entry_bound (p : PaidLoop S A) (fuel slots : Nat) (cap : ℝ) :
    p.Bound fuel slots (fun _ => True) (p.entryPrice fuel cap) := by
  have ge (n k s) : p.moment n k s ≤ p.entryPrice fuel cap n k s := by
    unfold entryPrice
    split
    · exact le_max_left _ _
    · exact le_rfl
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩
  · intro k _ s _
    simpa [moment, blocks] using ge 0 k s
  · intro n _ s _
    have g := ge n 0 s
    cases n <;> simpa [moment, blocks] using g
  · intro n _ k _ s _ a
    cases p.visit n k s a <;> trivial
  · intro n hn k _ s _
    refine le_trans ?_ (ge (n+1) (k+1) s)
    rw [split_moment]
    apply le_of_eq
    apply Finset.expect_congr rfl
    intro a _
    cases p.visit n k s a <;> simp [continuation, entryPrice, hn.ne]

/-- Supply `Bound` to the existing table argument without changing
the paid loop, its entry price, or the charges on any tape. -/
theorem Indexed.entry (b : p.Indexed live V) (start : live fuel slots p.start) :
    p.entryPrice fuel (V fuel slots p.start) fuel slots p.start = V fuel slots p.start := by
  rw [entryPrice, if_pos rfl, max_eq_right (b.le _ _ _ start)]

variable {X Pad Env : Type} [Fintype X] [Fintype Pad] [Nonempty Pad] [Fintype Env]

/-- The environment may determine both the setup cost and the whole
loop. Only their combined bound has to fit on average. The result is
the `moment` field of a signing `CostBound` when X is a query table. -/
theorem moment_of_retry (split : X × Pad ≃ Env × (Fin fuel → A)) (count : X → Nat)
    (loop : Env → PaidLoop S A) (safe : Env → S → Prop) (value : Env → Nat → Nat → S → ℝ)
    (valid : ∀ y, (loop y).Bound fuel slots (safe y) (value y))
    (cover : ∀ x z, let (y,tape) := split (x,z)
      count x ≤ (loop y).setup + (loop y).blocks fuel slots (loop y).start tape)
    (initial : (𝔼 y, blockRate BUDGET_SIGN ^ (loop y).setup *
      value y fuel slots (loop y).start) ≤ (2 : ℝ)^16) :
    (𝔼 x, blockRate BUDGET_SIGN ^ count x) ≤ (2 : ℝ)^16 := by
  let price (q : Env × (Fin fuel → A)) :=
    blockRate BUDGET_SIGN ^ ((loop q.1).setup + (loop q.1).blocks fuel slots (loop q.1).start q.2)
  have pad : (𝔼 x, blockRate BUDGET_SIGN ^ count x) =
      𝔼 q : X × Pad, blockRate BUDGET_SIGN ^ count q.1 := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp
  rw [pad]
  calc
    _ ≤ 𝔼 q, price (split q) := Finset.expect_le_expect fun q _ =>
      pow_le_pow_right₀ (blockRate_one _) (cover q.1 q.2)
    _ = 𝔼 q, price q := Fintype.expect_equiv split _ _ (fun _ => rfl)
    _ ≤ _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      refine le_trans ?_ initial
      apply Finset.expect_le_expect
      intro y _
      simp only [price, pow_add, ← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left
        ((valid y).le fuel slots le_rfl le_rfl _ (valid y).init)
        (pow_nonneg (zero_le_one.trans (blockRate_one _)) _)

#print axioms split_moment
#print axioms Indexed.le
#print axioms Bound.le
#print axioms entry_bound
#print axioms Indexed.entry
#print axioms moment_of_retry
end PaidLoop
end Alias29.SignRetry
