import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
The path gas (clyde-highdeep, piece A of the `wo2` counting route).  Pure algebra, no project
definitions; no `sorry`.

Positions `0, .., n-1` carry activities `a i >= 0`; a configuration is a set of chosen positions;
its weight is the product of the activities of the chosen positions times `B` to the number of
adjacent chosen pairs.  The two-state recursion `gasStep` (`z0` = weight of the configurations
whose last position is not chosen, `z1` = chosen) computes the partition function `Z`:

* `gas_eq_sum` (A1) : `Z = ∑_U ∏_(i ∈ U) a i * B ^ adj U`;
* `Z_le_pow` (A2) : if `B >= 1`, `rho >= 0` and `a i * (1 + B * rho) <= rho * (1 + rho)` for all
  `i`, then `z1 <= rho * z0` along the recursion and `Z <= (1 + rho) ^ n`;
* run version (every chosen position has a chosen neighbour), three-state recursion `runStep`
  (`u` = last not chosen, `p` = last chosen and still without a chosen neighbour, `s` = last
  chosen with a chosen neighbour): `Zrun_le_Z` (A3, first half) and `Zrun_le_pow` (A3, second
  half): `Zrun <= (1 + rho) ^ (number of adjacent pairs with both activities positive)`, so a block
  of `m` consecutive positive activities contributes at most `(1 + rho) ^ (m - 1)` and an
  isolated one contributes `1`.  Hypotheses: `0 <= rho`, `0 <= B`, `0 <= a i <= alpha <= 1` and
  `a i * B * alpha + a i * B * rho <= rho * (1 + rho)` (for `rho = 13/100`, `alpha = 3/200`,
  `a i * B <= 1001/1000` this is `0.1451 <= 0.1469`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace Gas
open Finset

/-- One step of the two-state recursion. -/
def gasStep (B a : ℚ) (z : ℚ × ℚ) : ℚ × ℚ := (z.1 + z.2, a * (z.1 + B * z.2))

/-- The recursion over the positions `0, .., n-1` from the state `z`. -/
def gasFrom (B : ℚ) : (n : ℕ) → (Fin n → ℚ) → ℚ × ℚ → ℚ × ℚ
  | 0, _, z => z
  | n + 1, a, z => gasFrom B n (Fin.tail a) (gasStep B (a 0) z)

/-- The partition function. -/
def Z (B : ℚ) (n : ℕ) (a : Fin n → ℚ) : ℚ :=
  (gasFrom B n a (1, 0)).1 + (gasFrom B n a (1, 0)).2

/-- The activity product of a configuration. -/
def wt (n : ℕ) (a : Fin n → ℚ) (U : Fin n → Bool) : ℚ := ∏ i, if U i then a i else 1

/-- The number of adjacent chosen pairs. -/
def adj : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, U => (if U 0 ∧ U 1 then 1 else 0) + adj (n + 1) (Fin.tail U)

/-- Whether the first position is chosen (`false` for no positions). -/
def hd : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, U => U 0

theorem wt_cons (n : ℕ) (a : Fin (n + 1) → ℚ) (b : Bool) (U : Fin n → Bool) :
    wt (n + 1) a (Fin.cons b U) = (if b then a 0 else 1) * wt n (Fin.tail a) U := by
  unfold wt
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  congr 1

theorem adj_cons (n : ℕ) (b : Bool) (U : Fin n → Bool) :
    adj (n + 1) (Fin.cons b U) = (if b ∧ hd n U then 1 else 0) + adj n U := by
  cases n with
  | zero =>
    show 0 = (if b ∧ false then 1 else 0) + 0
    simp
  | succ m =>
    show (if (Fin.cons b U : Fin (m + 2) → Bool) 0 ∧ (Fin.cons b U : Fin (m + 2) → Bool) 1
        then 1 else 0) + adj (m + 1) (Fin.tail (Fin.cons b U : Fin (m + 2) → Bool)) =
      (if b ∧ U 0 then 1 else 0) + adj (m + 1) U
    rw [Fin.cons_zero, Fin.cons_one, Fin.tail_cons]

theorem hd_cons (n : ℕ) (b : Bool) (U : Fin n → Bool) : hd (n + 1) (Fin.cons b U) = b := by
  show (Fin.cons b U : Fin (n + 1) → Bool) 0 = b
  rw [Fin.cons_zero]

theorem sum_cons_bool {M : Type} [AddCommMonoid M] (n : ℕ) (G : (Fin (n + 1) → Bool) → M) :
    ∑ U, G U = ∑ U : Fin n → Bool, (G (Fin.cons true U) + G (Fin.cons false U)) := by
  have hce : ∀ p : Bool × (Fin n → Bool), (Fin.consEquiv fun _ => Bool) p = Fin.cons p.1 p.2 :=
    fun p => rfl
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Bool) G, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hce, hce]

/-- (A1), with a general initial state: the partition function from `z` is the configuration
sum, the first chosen position weighted by `z.1 + B * z.2` and the others by `z.1 + z.2`. -/
theorem gasFrom_eq_sum (B : ℚ) :
    ∀ (n : ℕ) (a : Fin n → ℚ) (z : ℚ × ℚ),
      (gasFrom B n a z).1 + (gasFrom B n a z).2 =
        ∑ U : Fin n → Bool, wt n a U * B ^ adj n U * (z.1 + (if hd n U then B else 1) * z.2) := by
  intro n
  induction n with
  | zero =>
    intro a z
    rw [Fintype.sum_unique]
    show z.1 + z.2 = wt 0 a default * B ^ 0 * (z.1 + (if false then B else 1) * z.2)
    unfold wt
    rw [Fin.prod_univ_zero]
    simp
  | succ n ih =>
    intro a z
    show (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).1 +
        (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).2 = _
    rw [ih, sum_cons_bool]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [wt_cons, wt_cons, adj_cons, adj_cons, hd_cons, hd_cons]
    unfold gasStep
    by_cases h : hd n U = true
    · simp only [h, Bool.false_eq_true, if_true, if_false, and_true, pow_one, pow_zero, pow_add]
      ring
    · simp only [h, Bool.false_eq_true, if_true, if_false, and_false, pow_zero, pow_add]
      ring

/-- (A1): the partition function is the configuration sum. -/
theorem gas_eq_sum (B : ℚ) (n : ℕ) (a : Fin n → ℚ) :
    Z B n a = ∑ U : Fin n → Bool, wt n a U * B ^ adj n U := by
  unfold Z
  rw [gasFrom_eq_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp

/-! ### (A2) -/

/-- The invariant of (A2): `0 <= z0`, `0 <= z1 <= rho * z0`, `z0 + z1 <= (1 + rho) ^ k`. -/
theorem gasFrom_le {B ρ : ℚ} (hB : 1 ≤ B) (hρ : 0 ≤ ρ) :
    ∀ (n : ℕ) (a : Fin n → ℚ), (∀ i, 0 ≤ a i) → (∀ i, a i * (1 + B * ρ) ≤ ρ * (1 + ρ)) →
      ∀ (z : ℚ × ℚ) (k : ℕ), 0 ≤ z.1 → 0 ≤ z.2 → z.2 ≤ ρ * z.1 → z.1 + z.2 ≤ (1 + ρ) ^ k →
        0 ≤ (gasFrom B n a z).1 ∧ 0 ≤ (gasFrom B n a z).2 ∧
          (gasFrom B n a z).2 ≤ ρ * (gasFrom B n a z).1 ∧
          (gasFrom B n a z).1 + (gasFrom B n a z).2 ≤ (1 + ρ) ^ (k + n) := by
  intro n
  induction n with
  | zero =>
    intro a _ _ z k h0 h1 h2 h3
    exact ⟨h0, h1, h2, by rw [Nat.add_zero]; exact h3⟩
  | succ n ih =>
    intro a ha hc z k h0 h1 h2 h3
    have ha0 : 0 ≤ a 0 := ha 0
    have hc0 : a 0 * (1 + B * ρ) ≤ ρ * (1 + ρ) := hc 0
    have haρ : a 0 ≤ ρ := by
      have h1ρ : 0 < 1 + ρ := by linarith
      have : a 0 * (1 + ρ) ≤ ρ * (1 + ρ) :=
        le_trans (mul_le_mul_of_nonneg_left (by nlinarith) ha0) hc0
      exact le_of_mul_le_mul_right this h1ρ
    -- the key inequality `a (z0 + B z1) <= rho (z0 + z1)`, linear in `z1 ∈ [0, rho z0]`
    have hkey : a 0 * (z.1 + B * z.2) ≤ ρ * (z.1 + z.2) := by
      by_cases hab : a 0 * B ≤ ρ
      · nlinarith
      · have hab' := not_le.mp hab
        nlinarith
    show 0 ≤ (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).1 ∧
      0 ≤ (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).2 ∧
      (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).2 ≤
        ρ * (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).1 ∧
      (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).1 +
        (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).2 ≤ (1 + ρ) ^ (k + (n + 1))
    have h := ih (Fin.tail a) (fun i => ha i.succ) (fun i => hc i.succ) (gasStep B (a 0) z) (k + 1)
      (by unfold gasStep; show 0 ≤ z.1 + z.2; linarith)
      (by
        unfold gasStep
        show 0 ≤ a 0 * (z.1 + B * z.2)
        exact mul_nonneg ha0 (add_nonneg h0 (mul_nonneg (by linarith) h1)))
      (by unfold gasStep; show a 0 * (z.1 + B * z.2) ≤ ρ * (z.1 + z.2); exact hkey)
      (by
        unfold gasStep
        show z.1 + z.2 + a 0 * (z.1 + B * z.2) ≤ (1 + ρ) ^ (k + 1)
        rw [pow_succ]
        nlinarith [pow_nonneg (by linarith : (0 : ℚ) ≤ 1 + ρ) k])
    rw [show k + 1 + n = k + (n + 1) by omega] at h
    exact h

/-- (A2): `Z <= (1 + rho) ^ n`. -/
theorem Z_le_pow {B ρ : ℚ} (hB : 1 ≤ B) (hρ : 0 ≤ ρ) (n : ℕ) (a : Fin n → ℚ)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, a i * (1 + B * ρ) ≤ ρ * (1 + ρ)) :
    Z B n a ≤ (1 + ρ) ^ n := by
  have h := gasFrom_le hB hρ n a ha hc (1, 0) 0 zero_le_one le_rfl (by simpa using hρ)
    (by norm_num)
  unfold Z
  rw [Nat.zero_add] at h
  exact h.2.2.2

/-! ### The run gas (A3) -/

/-- One step of the three-state recursion `(u, p, s)`. -/
def runStep (B a : ℚ) (w : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (w.1 + w.2.2, a * w.1, a * B * (w.2.1 + w.2.2))

def runFrom (B : ℚ) : (n : ℕ) → (Fin n → ℚ) → ℚ × ℚ × ℚ → ℚ × ℚ × ℚ
  | 0, _, w => w
  | n + 1, a, w => runFrom B n (Fin.tail a) (runStep B (a 0) w)

/-- The run partition function: configurations in which every chosen position has a chosen
neighbour. -/
def Zrun (B : ℚ) (n : ℕ) (a : Fin n → ℚ) : ℚ :=
  (runFrom B n a (1, 0, 0)).1 + (runFrom B n a (1, 0, 0)).2.2

/-- The number of adjacent pairs of positive activities. -/
def pairPos : (n : ℕ) → (Fin n → ℚ) → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, a => (if 0 < a 0 ∧ 0 < a 1 then 1 else 0) + pairPos (n + 1) (Fin.tail a)

theorem runFrom_le_gasFrom {B : ℚ} (hB : 0 ≤ B) :
    ∀ (n : ℕ) (a : Fin n → ℚ), (∀ i, 0 ≤ a i) →
      ∀ (w : ℚ × ℚ × ℚ) (z : ℚ × ℚ), 0 ≤ w.1 → 0 ≤ w.2.1 → 0 ≤ w.2.2 →
        w.1 ≤ z.1 → w.2.1 + w.2.2 ≤ z.2 →
        0 ≤ (runFrom B n a w).1 ∧ 0 ≤ (runFrom B n a w).2.1 ∧ 0 ≤ (runFrom B n a w).2.2 ∧
          (runFrom B n a w).1 ≤ (gasFrom B n a z).1 ∧
          (runFrom B n a w).2.1 + (runFrom B n a w).2.2 ≤ (gasFrom B n a z).2 := by
  intro n
  induction n with
  | zero =>
    intro a _ w z h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  | succ n ih =>
    intro a ha w z h0 h1 h2 h3 h4
    have ha0 : 0 ≤ a 0 := ha 0
    show 0 ≤ (runFrom B n (Fin.tail a) (runStep B (a 0) w)).1 ∧
      0 ≤ (runFrom B n (Fin.tail a) (runStep B (a 0) w)).2.1 ∧
      0 ≤ (runFrom B n (Fin.tail a) (runStep B (a 0) w)).2.2 ∧
      (runFrom B n (Fin.tail a) (runStep B (a 0) w)).1 ≤
        (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).1 ∧
      (runFrom B n (Fin.tail a) (runStep B (a 0) w)).2.1 +
        (runFrom B n (Fin.tail a) (runStep B (a 0) w)).2.2 ≤
        (gasFrom B n (Fin.tail a) (gasStep B (a 0) z)).2
    refine ih (Fin.tail a) (fun i => ha i.succ) (runStep B (a 0) w) (gasStep B (a 0) z) ?_ ?_ ?_
      ?_ ?_
    · show 0 ≤ w.1 + w.2.2
      linarith
    · show 0 ≤ a 0 * w.1
      exact mul_nonneg ha0 h0
    · show 0 ≤ a 0 * B * (w.2.1 + w.2.2)
      exact mul_nonneg (mul_nonneg ha0 hB) (by linarith)
    · show w.1 + w.2.2 ≤ z.1 + z.2
      linarith
    · show a 0 * w.1 + a 0 * B * (w.2.1 + w.2.2) ≤ a 0 * (z.1 + B * z.2)
      nlinarith [mul_nonneg ha0 hB]

/-- (A3, first half): `Zrun <= Z`. -/
theorem Zrun_le_Z {B : ℚ} (hB : 0 ≤ B) (n : ℕ) (a : Fin n → ℚ) (ha : ∀ i, 0 ≤ a i) :
    Zrun B n a ≤ Z B n a := by
  have h := runFrom_le_gasFrom hB n a ha (1, 0, 0) (1, 0) zero_le_one le_rfl le_rfl le_rfl
    (by simp)
  unfold Zrun Z
  linarith [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- The invariant of (A3): `p <= alpha u`, `s <= rho u`, `p = s = 0` after a zero activity, and
`u + s <= (1 + rho) ^ (pairs so far)`. -/
theorem runFrom_le {B ρ α : ℚ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hα1 : α ≤ 1) :
    ∀ (n : ℕ) (a : Fin n → ℚ), (∀ i, 0 ≤ a i) → (∀ i, a i ≤ α) →
      (∀ i, a i * B * α + a i * B * ρ ≤ ρ * (1 + ρ)) →
      ∀ (w : ℚ × ℚ × ℚ) (prev : ℚ) (c : ℚ), 0 ≤ c →
        0 ≤ w.1 → 0 ≤ w.2.1 → 0 ≤ w.2.2 → w.2.1 ≤ α * w.1 → w.2.2 ≤ ρ * w.1 →
        (¬ 0 < prev → w.2.1 = 0 ∧ w.2.2 = 0) → w.1 + w.2.2 ≤ c →
        (runFrom B n a w).1 + (runFrom B n a w).2.2 ≤
          (1 + ρ) ^ pairPos (n + 1) (Fin.cons prev a) * c := by
  intro n
  induction n with
  | zero =>
    intro a _ _ _ w prev c _ _ _ _ _ _ _ hc
    show w.1 + w.2.2 ≤ (1 + ρ) ^ 0 * c
    rw [pow_zero, one_mul]
    exact hc
  | succ n ih =>
    intro a ha hα hc w prev c hc0 h0 h1 h2 hp hs hz hwc
    have ha0 : 0 ≤ a 0 := ha 0
    have hα0 : a 0 ≤ α := hα 0
    have hc00 : a 0 * B * α + a 0 * B * ρ ≤ ρ * (1 + ρ) := hc 0
    have hρ1 : 0 ≤ 1 + ρ := by linarith
    -- the key inequality `a B (p + s) <= rho (u + s)`
    have hkey : a 0 * B * (w.2.1 + w.2.2) ≤ ρ * (w.1 + w.2.2) := by
      have hαnn : 0 ≤ α := le_trans ha0 hα0
      have hab0 : 0 ≤ a 0 * B := mul_nonneg ha0 hB
      by_cases hab : a 0 * B ≤ ρ
      · nlinarith
      · have hab' := not_le.mp hab
        nlinarith
    have hpair : pairPos (n + 2) (Fin.cons prev a) =
        (if 0 < prev ∧ 0 < a 0 then 1 else 0) + pairPos (n + 1) (Fin.cons (a 0) (Fin.tail a)) := by
      show (if 0 < (Fin.cons prev a : Fin (n + 2) → ℚ) 0 ∧ 0 < (Fin.cons prev a : Fin (n + 2) → ℚ) 1
          then 1 else 0) +
        pairPos (n + 1) (Fin.tail (Fin.cons prev a : Fin (n + 2) → ℚ)) = _
      rw [Fin.cons_zero, Fin.cons_one, Fin.tail_cons, Fin.cons_self_tail]
    show (runFrom B n (Fin.tail a) (runStep B (a 0) w)).1 +
        (runFrom B n (Fin.tail a) (runStep B (a 0) w)).2.2 ≤
      (1 + ρ) ^ pairPos (n + 2) (Fin.cons prev a) * c
    rw [hpair, pow_add]
    -- the new state
    have hu' : 0 ≤ w.1 + w.2.2 := by linarith
    have hstep := ih (Fin.tail a) (fun i => ha i.succ) (fun i => hα i.succ) (fun i => hc i.succ)
      (runStep B (a 0) w) (a 0) ((1 + ρ) ^ (if 0 < prev ∧ 0 < a 0 then 1 else 0) * c)
      (mul_nonneg (pow_nonneg hρ1 _) hc0)
      hu'
      (show 0 ≤ a 0 * w.1 from mul_nonneg ha0 h0)
      (show 0 ≤ a 0 * B * (w.2.1 + w.2.2) from mul_nonneg (mul_nonneg ha0 hB) (by linarith))
      (show a 0 * w.1 ≤ α * (w.1 + w.2.2) by nlinarith)
      (show a 0 * B * (w.2.1 + w.2.2) ≤ ρ * (w.1 + w.2.2) from hkey)
      (by
        intro hna
        have : a 0 = 0 := le_antisymm (not_lt.mp hna) ha0
        show a 0 * w.1 = 0 ∧ a 0 * B * (w.2.1 + w.2.2) = 0
        rw [this]
        simp)
      (by
        show w.1 + w.2.2 + a 0 * B * (w.2.1 + w.2.2) ≤
          (1 + ρ) ^ (if 0 < prev ∧ 0 < a 0 then 1 else 0) * c
        by_cases hpos : 0 < prev ∧ 0 < a 0
        · rw [if_pos hpos, pow_one]
          nlinarith
        · rw [if_neg hpos, pow_zero, one_mul]
          by_cases hprev : 0 < prev
          · have hna : ¬ 0 < a 0 := fun h => hpos ⟨hprev, h⟩
            have : a 0 = 0 := le_antisymm (not_lt.mp hna) ha0
            rw [this]
            simpa using hwc
          · obtain ⟨hp0, hs0⟩ := hz hprev
            rw [hs0] at hwc
            rw [hp0, hs0]
            simpa using hwc)
    exact le_of_le_of_eq hstep (by ring)

/-- (A3, second half): `Zrun <= (1 + rho) ^ (adjacent pairs of positive activities)`. -/
theorem Zrun_le_pow {B ρ α : ℚ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ)
    (a : Fin n → ℚ)
    (ha : ∀ i, 0 ≤ a i) (hα : ∀ i, a i ≤ α)
    (hc : ∀ i, a i * B * α + a i * B * ρ ≤ ρ * (1 + ρ)) :
    Zrun B n a ≤ (1 + ρ) ^ pairPos n a := by
  have h := runFrom_le hB hρ hα1 n a ha hα hc (1, 0, 0) 0 1 zero_le_one zero_le_one le_rfl le_rfl
    (by simpa using hα0) (by simpa using hρ) (fun _ => ⟨rfl, rfl⟩) (by norm_num)
  have hpp : pairPos (n + 1) (Fin.cons 0 a) = pairPos n a := by
    cases n with
    | zero => rfl
    | succ m =>
      show (if (0 : ℚ) < (Fin.cons 0 a : Fin (m + 2) → ℚ) 0 ∧ 0 < (Fin.cons 0 a : Fin (m + 2) → ℚ) 1
          then 1 else 0) +
        pairPos (m + 1) (Fin.tail (Fin.cons 0 a : Fin (m + 2) → ℚ)) = pairPos (m + 1) a
      rw [Fin.cons_zero, Fin.tail_cons, if_neg (fun h => lt_irrefl 0 h.1), zero_add]
  unfold Zrun
  rw [hpp, mul_one] at h
  exact h

#print axioms gas_eq_sum
#print axioms Z_le_pow
#print axioms Zrun_le_Z
#print axioms Zrun_le_pow
end Gas
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
