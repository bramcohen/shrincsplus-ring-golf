import Mathlib.Tactic

/-!
# Generalized `hM1` balance and exact linear prefix factoring for the interior sum

1. **`lowCharge_le_10375_of_balance` (`docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md` §1):**
   Generalizes the hardcoded cap triples `(F ≤ 1533.5, J ≤ 2034, L ≤ 1144)` and
   `(F ≤ 1432, J ≤ 2135.5, L ≤ 1144)` on `Ledger2752.Sheet` (`scale = 5713/4002`) to the
   single combined hyperplane `F + J + L ≤ 9423/2` (`4711.5 µG`). Because `sheetCharge scale x`
   is definitionally `scale * (x * 10^6)` (`Ledger2752.charge S x`), any `Ledger2752.Sheet`
   caller applies `lowCharge_le_10375_of_balance` directly without pulling the 1,242-module
   `Uniform2754Tail` closure into CI `lean-smoke`. This covers:
   - the original `Interior` caps `(1533.5, 2034, 1144)`,
   - the `InteriorFold` caps `(1432, 2135.5, 1144)`, and
   - coarser per-pair `Interior` bounds paid out of `F`'s unused room under `BitTag4D`
     (`D ≤ 959`, `T ≤ 151` → `F ≤ 1110`, allowing `J ≤ 2457.5 µG` at `L ≤ 1144`, or up to
     `J ≤ 2777 µG` with `Late.bill` `L ≤ 864437447 / 2^20`).

2. **Exact Linear Prefix Factoring (`PrefixFactor` & `PushHorner`):**
   - In `InteriorFold` (`StepCensus 6.2` / `11.5.5`), for every block `b < j / 4` strictly before the
     first unresolved date `j`, the block transition matrix `M_b` depends only on `(u, q, e, prev)`
     and is independent of `(triple, j)`. Because `⌈(a + b) / D⌉ ≤ ⌈a / D⌉ + ⌈b / D⌉` for any `D > 0`
     and `M_b` has nonnegative integer entries, accumulating all state vectors entering at block `b`
     into one single backward Horner vector `hornerEval` executes each prefix matrix `M_b` once per
     `(u, q, e)` instead of 52 times, and is bounded above by the sum of individual rounded sweeps.
   - In `WalkPooledSweep2752` (`StepCensus 6.1.3` / `11.5.4.2` / `11.7.27`), `PushHorner` proves that
     evaluating `∑_{m=0}^M split(m) • P^m(R_m)` for any additive/linear push operator `P` by downward
     Horner `acc ↦ split(m) • R_m + P(acc)` from `M` down to `0` equals the unfactored sum identically.
-/
set_option autoImplicit false

namespace Uniform2752.HM1Balance
open Finset
open scoped Classical BigOperators

/-- `Ledger2752.charge` at sheet scale `scale`: `scale * (x * 10^6)`. -/
def sheetCharge (scale x : ℚ) : ℚ := scale * (x * 10^6)

/-- Combined paired and small-deep charge (`Ordinary2754.Triple.Repair.Lag.Physical.lowCharge`). -/
def lowChargeAt (scale pairedBill deepBill : ℚ) : ℚ :=
  sheetCharge scale pairedBill + sheetCharge scale deepBill

/-- Generalized `M1` balance theorem (`Uniform2754WorkerThreeInteriorFoldPlan.md` §1):
for any `(F, J, L)` satisfying `F + J + L ≤ 4711.5` (`9423 / 2`), the combined paired and
small-deep charge at candidate scale `5713 / 4002` is at most `108096324908263 / 10419000000 < 10375`. -/
theorem lowCharge_le_10375_of_balance {F J L scale pairedBill deepBill : ℚ}
    (hS : scale = 5713/4002)
    (paired : sheetCharge scale pairedBill ≤ (5713/4379 : ℚ) * (2786815191 / 10^6))
    (deep : deepBill ≤ (F + 123/1000 + J + L + 9199/1000) / 10^6)
    (balance : F + J + L ≤ 9423/2) :
    lowChargeAt scale pairedBill deepBill ≤ 10375 := by
  have hd1 : deepBill * 10^6 ≤ F + 123/1000 + J + L + 9199/1000 :=
    (le_div_iff₀ (by norm_num : (0 : ℚ) < 10^6)).mp deep
  have hlo : F + 123/1000 + J + L + 9199/1000 ≤ 4720822/1000 := by
    linarith only [balance]
  have hd2 : sheetCharge scale deepBill ≤ (5713/4002 : ℚ) * (4720822/1000) := by
    unfold sheetCharge
    rw [hS]
    exact mul_le_mul_of_nonneg_left (hd1.trans hlo) (by norm_num)
  unfold lowChargeAt
  linarith only [paired, hd2]

/-- The original `Interior` cap triple `(1533.5, 2034, 1144)` satisfies `F + J + L ≤ 4711.5`. -/
theorem balance_interior_caps {F J L : ℚ}
    (hF : F ≤ 3067/2) (hJ : J ≤ 2034) (hL : L ≤ 1144) :
    F + J + L ≤ 9423/2 := by
  linarith

/-- The `InteriorFold` cap reallocation `(1432, 2135.5, 1144)` satisfies `F + J + L ≤ 4711.5`. -/
theorem balance_interiorFold_caps {F J L : ℚ}
    (hF : F ≤ 1432) (hJ : J ≤ 4271/2) (hL : L ≤ 1144) :
    F + J + L ≤ 9423/2 := by
  linarith

/-- Reallocating `F`'s unused slack under `BitTag4D` (`D ≤ 959`, `T ≤ 151` → `F ≤ 1110`)
permits a coarse per-pair `Interior` bound up to `J ≤ 2457.5 µG` at `L ≤ 1144`. -/
theorem balance_bittag_coarse_interior {F J L : ℚ}
    (hF : F ≤ 1110) (hJ : J ≤ 4915/2) (hL : L ≤ 1144) :
    F + J + L ≤ 9423/2 := by
  linarith

/-- Combining `BitTag4D` (`F ≤ 1110`) with `Late.bill` (`L ≤ 864437447 / 2^20 ≈ 824.39`)
permits a coarse per-pair `Interior` bound up to `J ≤ 2777 µG` (`+641.5 µG` above `InteriorFold`). -/
theorem balance_bittag_lateBill {F J L : ℚ}
    (hF : F ≤ 1110) (hJ : J ≤ 2777) (hL : L ≤ (864437447 : ℚ) / 2^20) :
    F + J + L ≤ 9423/2 := by
  linarith

namespace PrefixFactor

/-- Natural-number upward division `⌈a / d⌉`, matching `ceildiv` in the reduction scripts. -/
def ceildiv (a d : ℕ) : ℕ := (a + d - 1) / d

theorem ceildiv_mono {a b : ℕ} (d : ℕ) (h : a ≤ b) : ceildiv a d ≤ ceildiv b d := by
  unfold ceildiv
  exact Nat.div_le_div_right (by omega)

theorem ceildiv_zero (d : ℕ) : ceildiv 0 d = 0 := by
  cases d with
  | zero => simp [ceildiv]
  | succ d =>
    unfold ceildiv
    simp [Nat.div_eq_of_lt (Nat.lt_succ_self d)]

private theorem le_mul_ceildiv (a : ℕ) {d : ℕ} (hd : 0 < d) : a ≤ d * ceildiv a d := by
  unfold ceildiv
  have h1 : a + d - 1 = d * ((a + d - 1) / d) + (a + d - 1) % d := (Nat.div_add_mod _ _).symm
  have h2 : (a + d - 1) % d < d := Nat.mod_lt _ hd
  omega

private theorem ceildiv_le_iff (a k : ℕ) {d : ℕ} (hd : 0 < d) :
    ceildiv a d ≤ k ↔ a ≤ d * k := by
  constructor
  · intro h
    exact le_trans (le_mul_ceildiv a hd) (Nat.mul_le_mul_left d h)
  · intro h
    unfold ceildiv
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hlt0 : d - 1 < d := by omega
      rw [Nat.zero_add, Nat.div_eq_of_lt hlt0]
      exact Nat.zero_le k
    · rw [Nat.mul_comm d k] at h
      have hlt : a + d - 1 < (k + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hdiv : (a + d - 1) / d < k + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
      omega

/-- Subadditivity of upward rounding: pooling vectors before rounding never increases the result. -/
theorem ceildiv_add_le (a b : ℕ) {d : ℕ} (hd : 0 < d) :
    ceildiv (a + b) d ≤ ceildiv a d + ceildiv b d := by
  rw [ceildiv_le_iff _ _ hd, Nat.mul_add]
  exact Nat.add_le_add (le_mul_ceildiv a hd) (le_mul_ceildiv b hd)

theorem ceildiv_sum_le {ι : Type} (s : Finset ι) (f : ι → ℕ) {d : ℕ} (hd : 0 < d) :
    ceildiv (∑ x ∈ s, f x) d ≤ ∑ x ∈ s, ceildiv (f x) d := by
  induction s using Finset.cons_induction with
  | empty => simp [ceildiv_zero]
  | cons x t hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (ceildiv_add_le _ _ hd) (Nat.add_le_add_left ih _)

/-- One rounded nonnegative integer matrix-vector transition step:
`(stepOp d M v) c = ⌈(∑ h, M c h * v h) / d⌉`. -/
def stepOp {m n : ℕ} (d : ℕ) (M : Fin m → Fin n → ℕ) (v : Fin n → ℕ) : Fin m → ℕ :=
  fun c => ceildiv (∑ h : Fin n, M c h * v h) d

theorem stepOp_mono {m n : ℕ} (d : ℕ) (M : Fin m → Fin n → ℕ)
    {u v : Fin n → ℕ} (huv : ∀ i, u i ≤ v i) :
    ∀ c, stepOp d M u c ≤ stepOp d M v c := by
  intro c
  apply ceildiv_mono
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (huv i)

theorem stepOp_add_le {m n : ℕ} {d : ℕ} (hd : 0 < d) (M : Fin m → Fin n → ℕ)
    (u v : Fin n → ℕ) (c : Fin m) :
    stepOp d M (fun i => u i + v i) c ≤ stepOp d M u c + stepOp d M v c := by
  unfold stepOp
  have eq : (∑ h : Fin n, M c h * (u h + v h)) =
      (∑ h : Fin n, M c h * u h) + (∑ h : Fin n, M c h * v h) := by
    simp only [Nat.mul_add, Finset.sum_add_distrib]
  rw [eq]
  exact ceildiv_add_le _ _ hd

theorem stepOp_sum_le {ι : Type} {m n : ℕ} {d : ℕ} (hd : 0 < d)
    (M : Fin m → Fin n → ℕ) (s : Finset ι) (f : ι → Fin n → ℕ) (c : Fin m) :
    stepOp d M (fun i => ∑ x ∈ s, f x i) c ≤ ∑ x ∈ s, stepOp d M (f x) c := by
  unfold stepOp
  have eq : (∑ h : Fin n, M c h * ∑ x ∈ s, f x h) =
      ∑ x ∈ s, ∑ h : Fin n, M c h * f x h := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [eq]
  exact ceildiv_sum_le s _ hd

/-- Propagate an individual vector from block `k` down to block `0`. -/
def propagate (sz : ℕ → ℕ) (d : ℕ) (M : ∀ b, Fin (sz b) → Fin (sz (b + 1)) → ℕ) :
    ∀ k, (Fin (sz k) → ℕ) → (Fin (sz 0) → ℕ)
  | 0, v => v
  | k + 1, v => propagate sz d M k (stepOp d (M k) v)

theorem propagate_mono (sz : ℕ → ℕ) (d : ℕ) (M : ∀ b, Fin (sz b) → Fin (sz (b + 1)) → ℕ) :
    ∀ k {u v : Fin (sz k) → ℕ}, (∀ i, u i ≤ v i) →
      ∀ c, propagate sz d M k u c ≤ propagate sz d M k v c
  | 0, _, _, huv, c => huv c
  | k + 1, _, _, huv, c => propagate_mono sz d M k (stepOp_mono d (M k) huv) c

theorem propagate_add_le (sz : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (M : ∀ b, Fin (sz b) → Fin (sz (b + 1)) → ℕ) :
    ∀ k (u v : Fin (sz k) → ℕ) (c : Fin (sz 0)),
      propagate sz d M k (fun i => u i + v i) c ≤
        propagate sz d M k u c + propagate sz d M k v c
  | 0, _, _, _ => le_rfl
  | k + 1, u, v, c =>
    le_trans
      (propagate_mono sz d M k (stepOp_add_le hd (M k) u v) c)
      (propagate_add_le sz hd M k _ _ c)

theorem propagate_sum_le {ι : Type} (sz : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (M : ∀ b, Fin (sz b) → Fin (sz (b + 1)) → ℕ)
    (k : ℕ) (s : Finset ι) (f : ι → Fin (sz k) → ℕ) (c : Fin (sz 0)) :
    propagate sz d M k (fun i => ∑ x ∈ s, f x i) c ≤
      ∑ x ∈ s, propagate sz d M k (f x) c := by
  induction s using Finset.cons_induction with
  | empty =>
    have h0 : ∀ k' (c' : Fin (sz 0)), propagate sz d M k' (fun _ => 0) c' = 0 := by
      intro k'
      induction k' with
      | zero => intro _; rfl
      | succ k' ih =>
        intro c'
        have hz : stepOp d (M k') (fun _ => 0) = fun _ => 0 := by
          funext i; simp [stepOp, ceildiv_zero]
        rw [propagate, hz]
        exact ih c'
    simp [h0 k c]
  | cons x t hx ih =>
    simp only [Finset.sum_cons]
    exact le_trans (propagate_add_le sz hd M k _ _ c) (Nat.add_le_add_left ih _)

/-- Single-pass backward Horner sweep from top block `k` down to block `0`:
`hornerDown sz d M src k acc` folds `acc ↦ src b + stepOp d (M b) acc` for `b = k - 1, …, 0`,
executing **one** `stepOp` matrix-vector product per block instead of propagating each block's
sources separately. -/
def hornerDown (sz : ℕ → ℕ) (d : ℕ) (M : ∀ b, Fin (sz b) → Fin (sz (b + 1)) → ℕ)
    (src : ∀ b, Fin (sz b) → ℕ) : ∀ k : ℕ, (Fin (sz k) → ℕ) → (Fin (sz 0) → ℕ)
  | 0, acc => acc
  | k + 1, acc => hornerDown sz d M src k (fun i => src k i + stepOp d (M k) acc i)

/-- Full backward Horner evaluation across blocks `0 .. K`, starting from `src K` at block `K`. -/
def hornerEval (sz : ℕ → ℕ) (d : ℕ) (M : ∀ b, Fin (sz b) → Fin (sz (b + 1)) → ℕ)
    (src : ∀ b, Fin (sz b) → ℕ) (K : ℕ) : Fin (sz 0) → ℕ :=
  hornerDown sz d M src K (src K)

theorem hornerDown_le_sum_propagate (sz : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (M : ∀ b, Fin (sz b) → Fin (sz (b + 1)) → ℕ)
    (src : ∀ b, Fin (sz b) → ℕ) :
    ∀ (k : ℕ) (acc : Fin (sz k) → ℕ) (c : Fin (sz 0)),
      hornerDown sz d M src k acc c ≤
        (∑ b ∈ range k, propagate sz d M b (src b) c) + propagate sz d M k acc c
  | 0, _, _ => by simp [hornerDown, propagate]
  | k + 1, acc, c => by
    dsimp only [hornerDown]
    have ih := hornerDown_le_sum_propagate sz hd M src k
      (fun i => src k i + stepOp d (M k) acc i) c
    have hsplit := propagate_add_le sz hd M k (src k) (stepOp d (M k) acc) c
    rw [Finset.sum_range_succ, add_assoc]
    exact le_trans ih (Nat.add_le_add_left hsplit _)

theorem hornerEval_le_sum_propagate (sz : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (M : ∀ b, Fin (sz b) → Fin (sz (b + 1)) → ℕ)
    (src : ∀ b, Fin (sz b) → ℕ) (K : ℕ) (c : Fin (sz 0)) :
    hornerEval sz d M src K c ≤
      ∑ b ∈ range (K + 1), propagate sz d M b (src b) c := by
  unfold hornerEval
  rw [Finset.sum_range_succ]
  exact hornerDown_le_sum_propagate sz hd M src K (src K) c

/-- **Exact Linear Prefix Factoring Theorem (`InteriorFold` blocks `0 .. K`):**
Evaluating a single backward Horner sweep `hornerEval sz d M (fun b i => ∑ a ∈ casesAt b, v b a i) K`
at block `0` (executing one rounded matrix-vector product per block) never exceeds the sum of
individual rounded sweeps `∑ b, ∑ a ∈ casesAt b, propagate sz d M b (v b a)` across all cases,
for any nonnegative initial weight vector `init`. -/
theorem horner_dot_le_indiv_sum {α : Type} (sz : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (M : ∀ b, Fin (sz b) → Fin (sz (b + 1)) → ℕ)
    (casesAt : ℕ → Finset α) (v : ∀ b, α → Fin (sz b) → ℕ)
    (init : Fin (sz 0) → ℕ) (K : ℕ) :
    (∑ c : Fin (sz 0), init c *
      hornerEval sz d M (fun b i => ∑ a ∈ casesAt b, v b a i) K c) ≤
    ∑ b ∈ range (K + 1), ∑ a ∈ casesAt b,
      ∑ c : Fin (sz 0), init c * propagate sz d M b (v b a) c := by
  have hpt : ∀ c : Fin (sz 0),
      hornerEval sz d M (fun b i => ∑ a ∈ casesAt b, v b a i) K c ≤
        ∑ b ∈ range (K + 1), ∑ a ∈ casesAt b, propagate sz d M b (v b a) c := by
    intro c
    refine le_trans
      (hornerEval_le_sum_propagate sz hd M (fun b i => ∑ a ∈ casesAt b, v b a i) K c) ?_
    exact Finset.sum_le_sum fun b _ => propagate_sum_le sz hd M b (casesAt b) (v b) c
  calc
    (∑ c : Fin (sz 0), init c *
        hornerEval sz d M (fun b i => ∑ a ∈ casesAt b, v b a i) K c)
      ≤ ∑ c : Fin (sz 0), init c *
          (∑ b ∈ range (K + 1), ∑ a ∈ casesAt b, propagate sz d M b (v b a) c) :=
        Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left (init c) (hpt c)
    _ = ∑ b ∈ range (K + 1), ∑ a ∈ casesAt b,
          ∑ c : Fin (sz 0), init c * propagate sz d M b (v b a) c := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_comm

end PrefixFactor

namespace PushHorner

/-- Downward Horner evaluation of `∑_{m=0}^M split(m) • P^[m](R m)` (`WalkPooledSweep2752.md` §Reproduction):
`pushDown P term k acc` folds `acc ↦ term (k - 1) + P acc` down to `0`, applying `P` once per step
instead of `O(M²)` times across separate `P^[m]` powers. -/
def pushDown {V : Type} [AddCommMonoid V] (P : V →+ V) (term : ℕ → V) : ℕ → V → V
  | 0, acc => acc
  | k + 1, acc => pushDown P term k (term k + P acc)

/-- Full downward Horner evaluation of `∑_{m=0}^M term m` transformed by powers `P^[m]`. -/
def pushHorner {V : Type} [AddCommMonoid V] (P : V →+ V) (term : ℕ → V) (M : ℕ) : V :=
  pushDown P term M (term M)

private theorem iterate_map_add {V : Type} [AddCommMonoid V] (P : V →+ V) :
    ∀ (k : ℕ) (x y : V), (P^[k]) (x + y) = (P^[k]) x + (P^[k]) y
  | 0, _, _ => rfl
  | k + 1, x, y => by
    simp only [Function.iterate_succ_apply', iterate_map_add P k x y, map_add]

theorem pushDown_eq_sum_add_iterate {V : Type} [AddCommMonoid V] (P : V →+ V) (term : ℕ → V) :
    ∀ (k : ℕ) (acc : V),
      pushDown P term k acc = (∑ m ∈ range k, (P^[m]) (term m)) + (P^[k]) acc
  | 0, acc => by simp [pushDown]
  | k + 1, acc => by
    dsimp only [pushDown]
    rw [pushDown_eq_sum_add_iterate P term k (term k + P acc)]
    rw [iterate_map_add P k (term k) (P acc), ← Function.iterate_succ_apply P k acc,
      Finset.sum_range_succ, add_assoc]

/-- Exact downward Horner identity for `WalkPooledSweep2752.md` (`∑_{m=0}^M split(m) • P^m(R_m)`):
evaluating `pushHorner P (fun m => split m • R m) M` applies `P` exactly `M` times and equals the
unfactored sum `∑ m ∈ range (M + 1), (P^[m]) (split m • R m)` without approximation loss. -/
theorem pushHorner_eq_sum_iterate {V : Type} [AddCommMonoid V] (P : V →+ V)
    (split : ℕ → ℕ) (R : ℕ → V) (M : ℕ) :
    pushHorner P (fun m => split m • R m) M =
      ∑ m ∈ range (M + 1), (P^[m]) (split m • R m) := by
  unfold pushHorner
  rw [pushDown_eq_sum_add_iterate, Finset.sum_range_succ]

end PushHorner

#print axioms lowCharge_le_10375_of_balance
#print axioms balance_interior_caps
#print axioms balance_interiorFold_caps
#print axioms balance_bittag_coarse_interior
#print axioms balance_bittag_lateBill
#print axioms PrefixFactor.ceildiv_add_le
#print axioms PrefixFactor.horner_dot_le_indiv_sum
#print axioms PushHorner.pushHorner_eq_sum_iterate

end Uniform2752.HM1Balance
