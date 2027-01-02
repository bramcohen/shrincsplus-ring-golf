import Alias29AdjustedTree

/-!
# Zero-bignum, stage-memoized, prefix-record verifier for `Alias29Check` (`C3`)

Implements `docs/reduction/Alias29CheckFast2752.md` (v2, `698acc250c`):
* Kernel-strict binary lookup banks `SBank` forced via `FastRows.canon` (no `eval%`).
* `C3a`: exact trinomial `trinom` for `broad` / `rare`, plus 7-scalar univariate `fastPolyCoef`
  for degree-≤6 coefficients of `poly`.
* `C3b`: stage-0 (`d = 0`) `stopAt` memoization using an explicit 12-bit index
  `(((k * 11 + s_xy) * 11 + z) * 2 + tz) < 4096` (only valid `k + s_xy + z ≤ 10, tz ≤ z`
  tuples evaluate `terminal`).
* `C3c`: stage-wide `StageItem` bank, `PlainTail` bank, 2-level `PrefixRec` bank,
  `evalGroupFromRec`, `checkStageFast`, `certifyFast`, `finishTwoStagesFast`, and
  `finishTwoStagesFast_eq`.
-/
namespace Alias29.Integer
open FastRows
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1400000

namespace CheckFast

/-! ## 1. Basic helpers (`canon`, `memo`, `summ`, `pascal`, `choose`) -/

private theorem canon_eq {α : Type} (n : Nat) (f : Nat → α) : canon n f = f n := by
  cases n <;> rfl

private theorem memo_eq (f : Nat → Nat) (n : Nat) : memo f n = f n := by
  cases n <;> rfl

private theorem summ_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    summ f n = summ g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [summ]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem summ_zero (n : Nat) : summ (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [summ, ih]

private theorem summ_add (f g : Nat → Nat) (n : Nat) :
    summ (fun i => f i + g i) n = summ f n + summ g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [summ, ih]
    omega

private theorem summ_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    summ (fun i => c * f i) n = c * summ f n := by
  induction n with
  | zero => simp [summ]
  | succ n ih =>
    simp only [summ, ih, Nat.mul_add]

private theorem summ_mul_right (f : Nat → Nat) (c : Nat) (n : Nat) :
    summ (fun i => f i * c) n = summ f n * c := by
  induction n with
  | zero => simp [summ]
  | succ n ih =>
    simp only [summ, ih, Nat.add_mul]

private theorem summ_shift_one (f : Nat → Nat) (n : Nat) :
    summ (fun i => if i = 0 then 0 else f (i - 1)) (n + 1) = summ f n := by
  induction n with
  | zero => simp [summ]
  | succ n ih =>
    simp only [summ, ih]
    simp

private theorem total3_congr {f g : Nat → Triple} {n : Nat} (h : ∀ i < n, f i = g i) :
    total3 f n = total3 g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total3]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem tree_test_congr {f g : Nat → Nat} (t : Tree) (h : ∀ k, f k = g k) :
    Tree.test f t = Tree.test g t := by
  induction t with
  | leaf k v => simp [Tree.test, h k]
  | split p l r ihl ihr => simp [Tree.test, ihl, ihr]

private def pascal : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => pascal n k + pascal n (k + 1)

private theorem pascal_zero_right (n : Nat) : pascal n 0 = 1 := by
  cases n <;> rfl

private theorem pascal_one_right (n : Nat) : pascal n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascal, pascal_zero_right, ih]; omega

private theorem pascal_eq_zero_of_lt {n k : Nat} (h : n < k) : pascal n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [pascal, ih (by omega : n < k), ih (by omega : n < k + 1)]

private theorem pascal_mul (n k : Nat) :
    pascal n k * (n - k) = pascal n (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero => simp [pascal]
  | succ n ih =>
    cases k with
    | zero =>
      simp [pascal_zero_right, pascal_one_right]
    | succ k =>
      by_cases h : n < k + 1
      · have h1 : n - k = 0 ∨ n = k := by omega
        rcases h1 with h0 | rfl
        · have hz1 : pascal n k = 0 := pascal_eq_zero_of_lt (by omega)
          have hz2 : pascal n (k + 1) = 0 := pascal_eq_zero_of_lt (by omega)
          have hz3 : pascal n (k + 2) = 0 := pascal_eq_zero_of_lt (by omega)
          simp [pascal, hz1, hz2, hz3]
        · have hz2 : pascal n (n + 1) = 0 := pascal_eq_zero_of_lt (by omega)
          have hz3 : pascal n (n + 2) = 0 := pascal_eq_zero_of_lt (by omega)
          simp [pascal, hz2, hz3]
      · have h1 := ih k
        have h2 := ih (k + 1)
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        simp only [pascal]
        calc
          (pascal n k + pascal n (k + 1)) * (n - k)
              = pascal n k * (n - k) + pascal n (k + 1) * (n - k) := Nat.add_mul _ _ _
          _ = pascal n (k + 1) * (k + 1) + pascal n (k + 1) * ((n - (k + 1)) + 1) := by
                rw [h1, hsub]
          _ = pascal n (k + 1) * (k + 2) + pascal n (k + 1) * (n - (k + 1)) := by
                rw [Nat.mul_add, Nat.mul_one]
                have : pascal n (k + 1) * (k + 1) + pascal n (k + 1) =
                    pascal n (k + 1) * (k + 2) := by
                  rw [Nat.mul_succ]
                omega
          _ = pascal n (k + 1) * (k + 2) + pascal n (k + 2) * (k + 2) := by rw [h2]
          _ = (pascal n (k + 1) + pascal n (k + 2)) * (k + 2) := (Nat.add_mul _ _ _).symm

private theorem choose_eq_pascal (n k : Nat) : choose n k = pascal n k := by
  induction k with
  | zero => exact (pascal_zero_right n).symm
  | succ k ih =>
    rw [choose, ih, pascal_mul, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-! ## 2. Kernel-strict lookup bank `SBank` -/

inductive SBank (α : Type) where
  | leaf (v : α)
  | bit (l r : SBank α)

def SBank.get {α : Type} : SBank α → Nat → α
  | .leaf v, _ => v
  | .bit l r, idx => if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

def forceNat {β : Type} (x : Nat) (k : Nat → β) : β := canon x k

private theorem forceNat_eq {β : Type} (x : Nat) (k : Nat → β) : forceNat x k = k x :=
  canon_eq x k

def strictLeaf {α : Type} (force : α → (α → SBank α) → SBank α) (x : α) : SBank α :=
  force x SBank.leaf

def strictBit {α : Type} (force : α → (α → SBank α) → SBank α) (l r : SBank α) : SBank α :=
  match l, r with
  | .leaf xl, .leaf xr => force xl fun xl' => force xr fun xr' => .bit (.leaf xl') (.leaf xr')
  | .leaf xl, .bit rl rr => force xl fun xl' => .bit (.leaf xl') (.bit rl rr)
  | .bit ll lr, .leaf xr => force xr fun xr' => .bit (.bit ll lr) (.leaf xr')
  | .bit ll lr, .bit rl rr => .bit (.bit ll lr) (.bit rl rr)

def buildStrict {α : Type} (force : α → (α → SBank α) → SBank α)
    (f : Nat → α) : Nat → Nat → Nat → SBank α
  | 0, base, _ => strictLeaf force (f base)
  | d + 1, base, stride =>
      strictBit force (buildStrict force f d base (2 * stride))
                      (buildStrict force f d (base + stride) (2 * stride))

def withStrict {α β : Type} (force : α → (α → β) → β)
    (b : SBank α) (k : SBank α → β) : β :=
  match b with
  | .leaf x => force x fun x' => k (.leaf x')
  | .bit l r => k (.bit l r)

private theorem strictLeaf_eq {α : Type} (force : α → (α → SBank α) → SBank α)
    (hforce : ∀ x k, force x k = k x) (x : α) :
    strictLeaf force x = .leaf x := hforce x _

private theorem strictBit_eq {α : Type} (force : α → (α → SBank α) → SBank α)
    (hforce : ∀ x k, force x k = k x) (l r : SBank α) :
    strictBit force l r = .bit l r := by
  cases l <;> cases r <;> simp [strictBit, hforce]

private theorem withStrict_eq {α β : Type} (force : α → (α → β) → β)
    (hforce : ∀ x k, force x k = k x) (b : SBank α) (k : SBank α → β) :
    withStrict force b k = k b := by
  cases b <;> simp [withStrict, hforce]

private theorem buildStrict_get {α : Type} (force : α → (α → SBank α) → SBank α)
    (hforce : ∀ x k, force x k = k x) (f : Nat → α) :
    ∀ (d base stride idx : Nat), idx < 2 ^ d →
      (buildStrict force f d base stride).get idx = f (base + stride * idx)
  | 0, base, stride, idx, h => by
    have h0 : idx = 0 := by simp at h; omega
    rw [h0, buildStrict, strictLeaf_eq force hforce, SBank.get]
    simp
  | d + 1, base, stride, idx, h => by
    rw [buildStrict, strictBit_eq force hforce, SBank.get]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : idx / 2 < 2 ^ d := by omega
    by_cases he : idx % 2 = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      rw [buildStrict_get force hforce f d base (2 * stride) (idx / 2) hdiv]
      congr 1
      have : 2 * (idx / 2) = idx := by omega
      rw [Nat.mul_assoc, this]
    · have hne : (idx % 2 == 0) = false := by simp [he]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [buildStrict_get force hforce f d (base + stride) (2 * stride) (idx / 2) hdiv]
      congr 1
      have : 2 * (idx / 2) + 1 = idx := by omega
      calc
        base + stride + 2 * stride * (idx / 2)
            = base + stride * (2 * (idx / 2) + 1) := by
                rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 stride, Nat.mul_assoc]
                omega
        _ = base + stride * idx := by rw [this]

private theorem buildStrict_get0 {α : Type} (force : α → (α → SBank α) → SBank α)
    (hforce : ∀ x k, force x k = k x) (f : Nat → α) (d idx : Nat) (h : idx < 2 ^ d) :
    (buildStrict force f d 0 1).get idx = f idx := by
  rw [buildStrict_get force hforce f d 0 1 idx h]
  simp

/-! ## 3. Base-`R` polynomial engine (`trinom_eq` and `fastPolyCoef_eq`) -/

private def eval1R (Q : Nat → Nat) (M : Nat) : Nat :=
  summ (fun i => Q i * R ^ i) M

private theorem R_pos : 0 < R := Nat.pow_pos (by decide : 0 < 2)

private theorem eval1R_lt {Q : Nat → Nat} {M : Nat} (hQ : ∀ i < M, Q i < R) :
    eval1R Q M < R ^ M := by
  induction M with
  | zero => simp [eval1R, summ]
  | succ M ih =>
    have h1 : eval1R Q M < R ^ M := ih (fun i hi => hQ i (by omega))
    have h2 : Q M < R := hQ M (by omega)
    simp only [eval1R, summ]
    calc
      eval1R Q M + Q M * R ^ M < R ^ M + Q M * R ^ M := Nat.add_lt_add_right h1 _
      _ = (Q M + 1) * R ^ M := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ R * R ^ M := Nat.mul_le_mul_right _ h2
      _ = R ^ (M + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem eval1R_split (Q : Nat → Nat) (k M : Nat) (hk : k ≤ M) :
    eval1R Q M = eval1R Q k + summ (fun j => Q (k + j) * R ^ j) (M - k) * R ^ k := by
  induction M with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp [eval1R, summ]
  | succ M ih =>
    by_cases hkm : k = M + 1
    · subst hkm
      simp [eval1R, summ]
    · have hk' : k ≤ M := by omega
      have hsub : M + 1 - k = (M - k) + 1 := by omega
      rw [hsub]
      simp only [eval1R, summ]
      rw [ih hk', Nat.add_mul, Nat.add_assoc]
      congr 1
      rw [Nat.mul_assoc, ← Nat.pow_add,
        show k + (M - k) = M by omega, show M - k + k = M by omega]

private theorem coef_eval1R {Q : Nat → Nat} {M k : Nat}
    (hQ : ∀ i < M, Q i < R) (hk : k < M) :
    (eval1R Q M >>> (720 * k)) % R = Q k := by
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (720 * k) = R ^ k := by rw [R, ← Nat.pow_mul]
  rw [hpow, eval1R_split Q k M (by omega)]
  have hlow : eval1R Q k < R ^ k := eval1R_lt (fun i hi => hQ i (by omega))
  have hrk : 0 < R ^ k := Nat.pow_pos R_pos
  rw [Nat.add_mul_div_right _ _ hrk, Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hsub : M - k = (M - k - 1) + 1 := by omega
  have hrest : summ (fun j => Q (k + j) * R ^ j) (M - k) =
      Q k + summ (fun j => Q (k + (j + 1)) * R ^ j) (M - k - 1) * R := by
    have aux : ∀ m, summ (fun j => Q (k + j) * R ^ j) (m + 1) =
        Q k + summ (fun j => Q (k + (j + 1)) * R ^ j) m * R := by
      intro m
      induction m with
      | zero => simp [summ]
      | succ m ihm =>
        simp only [summ, ihm, Nat.add_mul, Nat.add_assoc]
        congr 1
        rw [Nat.mul_assoc, ← Nat.pow_succ]
    rw [hsub, aux]
  rw [hrest, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hQ k hk)]

private def eval2D (P : Nat → Nat → Nat) (A C : Nat) : Nat :=
  summ (fun c => summ (fun a => P a c * R ^ (a + 29 * c)) (A + 1)) (C + 1)

private theorem eval2D_eq_eval1R (P : Nat → Nat → Nat) (A C : Nat) (hA : A < 29) :
    eval2D P A C =
      eval1R (fun idx => if idx % 29 ≤ A then P (idx % 29) (idx / 29) else 0) (29 * (C + 1)) := by
  induction C with
  | zero =>
    simp only [eval2D, eval1R, summ, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    have hsplit : ∀ m, m ≤ 29 →
        summ (fun idx => (if idx % 29 ≤ A then P (idx % 29) (idx / 29) else 0) * R ^ idx) m =
        summ (fun a => P a 0 * R ^ a) (min m (A + 1)) := by
      intro m hm
      induction m with
      | zero => simp [summ]
      | succ m ihm =>
        simp only [summ, ihm (by omega)]
        have hmod : m % 29 = m := Nat.mod_eq_of_lt (by omega)
        have hdiv : m / 29 = 0 := Nat.div_eq_of_lt (by omega)
        by_cases hma : m ≤ A
        · rw [show min (m + 1) (A + 1) = m + 1 by omega, show min m (A + 1) = m by omega,
            summ, hmod, hdiv, if_pos hma]
        · rw [show min (m + 1) (A + 1) = A + 1 by omega, show min m (A + 1) = A + 1 by omega,
            hmod, if_neg hma, Nat.zero_mul, Nat.add_zero]
    rw [hsplit 29 (Nat.le_refl 29), show min 29 (A + 1) = A + 1 by omega]
  | succ C ih =>
    simp only [eval2D, summ] at ih ⊢
    rw [ih]
    have hmul : 29 * (C + 2) = 29 * (C + 1) + 29 := by omega
    rw [eval1R, hmul]
    have hadd : ∀ m, m ≤ 29 →
        summ (fun idx => (if idx % 29 ≤ A then P (idx % 29) (idx / 29) else 0) * R ^ idx)
          (29 * (C + 1) + m) =
        summ (fun idx => (if idx % 29 ≤ A then P (idx % 29) (idx / 29) else 0) * R ^ idx)
          (29 * (C + 1)) +
        summ (fun a => P a (C + 1) * R ^ (a + 29 * (C + 1))) (min m (A + 1)) := by
      intro m hm
      induction m with
      | zero => simp [summ]
      | succ m ihm =>
        have hstep : 29 * (C + 1) + (m + 1) = (29 * (C + 1) + m) + 1 := by omega
        rw [hstep, summ, ihm (by omega)]
        have hmod : (29 * (C + 1) + m) % 29 = m := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (29 * (C + 1) + m) / 29 = C + 1 := by
          rw [Nat.mul_add_div (by decide : 0 < 29), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        by_cases hma : m ≤ A
        · rw [show min (m + 1) (A + 1) = m + 1 by omega, show min m (A + 1) = m by omega,
            summ, hmod, hdiv, if_pos hma, Nat.add_assoc, Nat.add_comm (29 * (C + 1)) m]
        · rw [show min (m + 1) (A + 1) = A + 1 by omega, show min m (A + 1) = A + 1 by omega,
            hmod, if_neg hma, Nat.zero_mul, Nat.add_zero]
    rw [hadd 29 (Nat.le_refl 29), show min 29 (A + 1) = A + 1 by omega]
    rfl

private theorem coef_eval2D {P : Nat → Nat → Nat} {A C a c : Nat}
    (hA : A < 29) (hR : ∀ i ≤ A, ∀ j ≤ C, P i j < R)
    (ha : a ≤ A) (hc : c ≤ C) :
    coef (eval2D P A C) a c = P a c := by
  unfold coef
  rw [eval2D_eq_eval1R P A C hA]
  have hQ : ∀ idx < 29 * (C + 1),
      (if idx % 29 ≤ A then P (idx % 29) (idx / 29) else 0) < R := by
    intro idx hidx
    by_cases h : idx % 29 ≤ A
    · rw [if_pos h]; exact hR (idx % 29) h (idx / 29) (by omega)
    · rw [if_neg h]; exact R_pos
  rw [coef_eval1R hQ (by omega)]
  have hmod : (a + 29 * c) % 29 = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (a + 29 * c) / 29 = c := by
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 29), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [hmod, hdiv, if_pos ha]

private theorem eval2D_mul_Y (P : Nat → Nat → Nat) (A C w : Nat)
    (hC : ∀ a ≤ A, P a (C + 1) = 0) :
    eval2D P A C * (1 + w * R ^ 29) =
      eval2D (fun a c => P a c + if c = 0 then 0 else w * P a (c - 1)) A (C + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  unfold eval2D
  have h1 : summ (fun c => summ (fun a => P a c * R ^ (a + 29 * c)) (A + 1)) (C + 1) =
      summ (fun c => summ (fun a => P a c * R ^ (a + 29 * c)) (A + 1)) (C + 2) := by
    simp only [summ]
    have hz : summ (fun a => P a (C + 1) * R ^ (a + 29 * (C + 1))) (A + 1) = 0 := by
      rw [← summ_zero (A + 1)]
      exact summ_congr fun a ha => by rw [hC a (by omega), Nat.zero_mul]
    rw [hz, Nat.add_zero]
  have h2 : summ (fun c => summ (fun a => P a c * R ^ (a + 29 * c)) (A + 1)) (C + 1) * (w * R ^ 29) =
      summ (fun c => summ (fun a => (if c = 0 then 0 else w * P a (c - 1)) * R ^ (a + 29 * c))
        (A + 1)) (C + 2) := by
    rw [← summ_mul_right]
    have hinner : summ (fun c => summ (fun a => P a c * R ^ (a + 29 * c)) (A + 1) * (w * R ^ 29)) (C + 1) =
        summ (fun c => summ (fun a => w * P a c * R ^ (a + 29 * (c + 1))) (A + 1)) (C + 1) := by
      refine summ_congr fun c _ => ?_
      rw [← summ_mul_right]
      refine summ_congr fun a _ => ?_
      calc
        P a c * R ^ (a + 29 * c) * (w * R ^ 29)
            = w * P a c * (R ^ (a + 29 * c) * R ^ 29) := by
                rw [Nat.mul_assoc, Nat.mul_comm (R ^ (a + 29 * c)), ← Nat.mul_assoc,
                  Nat.mul_comm (P a c) w, Nat.mul_assoc]
        _ = w * P a c * R ^ (a + 29 * (c + 1)) := by
              rw [← Nat.pow_add, show a + 29 * c + 29 = a + 29 * (c + 1) by omega]
    rw [hinner, ← summ_shift_one
      (fun c => summ (fun a => w * P a c * R ^ (a + 29 * (c + 1))) (A + 1)) (C + 1)]
    refine summ_congr fun c _ => ?_
    cases c with
    | zero => simp [summ_zero]
    | succ c => simp
  rw [h1, h2, ← summ_add]
  refine summ_congr fun c _ => ?_
  rw [← summ_add]
  refine summ_congr fun a _ => by rw [Nat.add_mul]

private theorem eval2D_mul_pair (P : Nat → Nat → Nat) (A C w : Nat)
    (hA : ∀ c ≤ C, P (A + 1) c = 0) (hC : ∀ a ≤ A + 1, P a (C + 1) = 0) :
    eval2D P A C * pair w =
      eval2D (fun a c => P a c + (if a = 0 then 0 else w * P (a - 1) c) +
        (if c = 0 then 0 else w * P a (c - 1))) (A + 1) (C + 1) := by
  have hp : pair w = (1 + w * R ^ 29) + w * R := by
    unfold pair; rw [Nat.mul_add]; omega
  rw [hp, Nat.mul_add]
  have h1 : eval2D P A C * (1 + w * R ^ 29) =
      eval2D (fun a c => P a c + if c = 0 then 0 else w * P a (c - 1)) (A + 1) (C + 1) := by
    have hpad : eval2D P A C = eval2D P (A + 1) C := by
      unfold eval2D
      refine summ_congr fun c hc => ?_
      simp only [summ]
      rw [hA c (by omega), Nat.zero_mul, Nat.add_zero]
    rw [hpad]
    exact eval2D_mul_Y P (A + 1) C w hC
  have h2 : eval2D P A C * (w * R) =
      eval2D (fun a c => if a = 0 then 0 else w * P (a - 1) c) (A + 1) (C + 1) := by
    unfold eval2D
    rw [← summ_mul_right]
    have hpad : summ (fun c => summ (fun a => P a c * R ^ (a + 29 * c)) (A + 1) * (w * R)) (C + 1) =
        summ (fun c => summ (fun a => (if a = 0 then 0 else w * P (a - 1) c) * R ^ (a + 29 * c))
          (A + 2)) (C + 1) := by
      refine summ_congr fun c _ => ?_
      rw [← summ_mul_right]
      have hinner : summ (fun a => P a c * R ^ (a + 29 * c) * (w * R)) (A + 1) =
          summ (fun a => w * P a c * R ^ ((a + 1) + 29 * c)) (A + 1) := by
        refine summ_congr fun a _ => ?_
        calc
          P a c * R ^ (a + 29 * c) * (w * R)
              = w * P a c * (R ^ (a + 29 * c) * R) := by
                  rw [Nat.mul_assoc, Nat.mul_comm (R ^ (a + 29 * c)), ← Nat.mul_assoc,
                    Nat.mul_comm (P a c) w, Nat.mul_assoc]
          _ = w * P a c * R ^ ((a + 1) + 29 * c) := by
                rw [← Nat.pow_succ, show a + 29 * c + 1 = (a + 1) + 29 * c by omega]
      rw [hinner, ← summ_shift_one (fun a => w * P a c * R ^ ((a + 1) + 29 * c)) (A + 1)]
      refine summ_congr fun a _ => ?_
      cases a with
      | zero => simp
      | succ a => simp
    rw [hpad]
    simp only [summ]
    have hz : summ (fun a => (if a = 0 then 0 else w * P (a - 1) (C + 1)) * R ^ (a + 29 * (C + 1)))
        (A + 2) = 0 := by
      rw [← summ_zero (A + 2)]
      refine summ_congr fun a ha => ?_
      cases a with
      | zero => simp
      | succ a =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [hC a (by omega), Nat.mul_zero, Nat.zero_mul]
    rw [hz, Nat.add_zero]
  rw [h1, h2]
  unfold eval2D
  rw [← summ_add]
  refine summ_congr fun c _ => ?_
  rw [← summ_add]
  refine summ_congr fun a _ => ?_
  rw [← Nat.add_mul, ← Nat.add_mul]
  congr 1; omega

private def stepN (w : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  f m + if m = 0 then 0 else w * f (m - 1)

private def alphaPoly (f : Nat → Nat) (a c : Nat) : Nat :=
  f (a + c) * pascal (a + c) a

private theorem alphaPoly_step (f : Nat → Nat) (w a c : Nat) :
    alphaPoly (stepN w f) a c =
      alphaPoly f a c + (if a = 0 then 0 else w * alphaPoly f (a - 1) c) +
        (if c = 0 then 0 else w * alphaPoly f a (c - 1)) := by
  unfold alphaPoly stepN
  cases a with
  | zero =>
    cases c with
    | zero => simp [pascal_zero_right]
    | succ c =>
      simp only [Nat.zero_add, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pascal_zero_right,
        Nat.mul_one]
      omega
  | succ a =>
    cases c with
    | zero =>
      simp only [Nat.add_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hdiag : ∀ m, pascal m m = 1 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => simp [pascal, ihm, pascal_eq_zero_of_lt (by omega : m < m + 1)]
      rw [hdiag (a + 1), hdiag a, Nat.mul_one, Nat.mul_one]
      omega
    | succ c =>
      have hsum : a + 1 + (c + 1) = (a + c + 1) + 1 := by omega
      have hsub1 : a + (c + 1) = a + c + 1 := by omega
      have hsub2 : a + 1 + c = a + c + 1 := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsum, hsub1, hsub2, pascal]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
      omega

private theorem eval2D_alpha_mul_pair (f : Nat → Nat) (M w : Nat)
    (hsupp : ∀ m > M, f m = 0) :
    eval2D (alphaPoly f) M M * pair w = eval2D (alphaPoly (stepN w f)) (M + 1) (M + 1) := by
  rw [eval2D_mul_pair (alphaPoly f) M M w
    (fun c _ => by unfold alphaPoly; rw [hsupp (M + 1 + c) (by omega), Nat.zero_mul])
    (fun a _ => by unfold alphaPoly; rw [hsupp (a + (M + 1)) (by omega), Nat.zero_mul])]
  unfold eval2D
  refine summ_congr fun c _ => summ_congr fun a _ => by rw [alphaPoly_step]

private theorem eval2D_alpha_pow_pair (f : Nat → Nat) (M w k : Nat)
    (hsupp : ∀ m > M, f m = 0) :
    eval2D (alphaPoly f) M M * pair w ^ k =
      eval2D (alphaPoly (Nat.iterate (stepN w) k f)) (M + k) (M + k) := by
  induction k generalizing f M with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, eval2D_alpha_mul_pair f M w hsupp]
    have hsupp' : ∀ m > M + 1, stepN w f m = 0 := by
      intro m hm; unfold stepN
      rw [hsupp m (by omega), if_neg (by omega), hsupp (m - 1) (by omega), Nat.mul_zero]
    rw [ih (stepN w f) (M + 1) hsupp',
      (Nat.iterate_succ_apply (stepN w) k f).symm, show M + 1 + k = M + (k + 1) by omega]

private def unitF : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

private theorem eval2D_unit : eval2D (alphaPoly unitF) 0 0 = 1 := by
  simp [eval2D, summ, alphaPoly, unitF, pascal_zero_right]

private theorem iter_stepN_one (N m : Nat) :
    Nat.iterate (stepN 1) N unitF m = pascal N m := by
  induction N generalizing m with
  | zero => cases m <;> rfl
  | succ N ih =>
    rw [Nat.iterate_succ_apply']
    unfold stepN
    cases m with
    | zero => simp [ih 0, pascal_zero_right]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.one_mul, ih, pascal]
      omega

private theorem stepN_bound (w B : Nat) (f : Nat → Nat) (hf : ∀ m, f m ≤ B) :
    ∀ m, stepN w f m ≤ (1 + w) * B := by
  intro m
  unfold stepN
  have h1 := hf m
  by_cases hm : m = 0
  · rw [if_pos hm, Nat.add_zero]
    calc f m ≤ B := h1
      _ = 1 * B := (Nat.one_mul B).symm
      _ ≤ (1 + w) * B := Nat.mul_le_mul_right B (by omega)
  · rw [if_neg hm]
    calc f m + w * f (m - 1) ≤ B + w * B := Nat.add_le_add h1 (Nat.mul_le_mul_left w (hf (m - 1)))
      _ = (1 + w) * B := by rw [Nat.add_mul, Nat.one_mul]

private theorem iter_stepN_bound (w B k : Nat) (f : Nat → Nat) (hf : ∀ m, f m ≤ B) :
    ∀ m, Nat.iterate (stepN w) k f m ≤ (1 + w) ^ k * B := by
  induction k generalizing f B with
  | zero => simpa using hf
  | succ k ih =>
    intro m
    rw [Nat.iterate_succ_apply]
    have h := ih ((1 + w) * B) (stepN w f) (stepN_bound w B f hf) m
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact h

private theorem pascal_le_two_pow (n k : Nat) : pascal n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero => cases k <;> simp [pascal]
  | succ n ih =>
    cases k with
    | zero => rw [pascal_zero_right]; exact Nat.one_le_pow _ _ (by decide)
    | succ k =>
      simp only [pascal, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih k) (ih (k + 1))

def trinom (N a c : Nat) : Nat :=
  if N ≤ 28 ∧ a + c ≤ N then choose N (a + c) * choose (a + c) a
  else coef (pair 1 ^ N) a c

theorem trinom_eq (N a c : Nat) (hac : a + c ≤ N) :
    trinom N a c = coef (pair 1 ^ N) a c := by
  unfold trinom
  by_cases hN : N ≤ 28
  · rw [if_pos ⟨hN, hac⟩, choose_eq_pascal, choose_eq_pascal]
    have heq : pair 1 ^ N = eval2D (alphaPoly (Nat.iterate (stepN 1) N unitF)) N N := by
      have h := eval2D_alpha_pow_pair unitF 0 1 N (fun m hm => by cases m <;> simp [unitF] at hm ⊢)
      rw [eval2D_unit, Nat.one_mul, Nat.zero_add] at h
      exact h
    rw [heq, coef_eval2D (by omega) ?_ (by omega) (by omega), alphaPoly, iter_stepN_one]
    intro i hi j hj
    unfold alphaPoly
    rw [iter_stepN_one]
    have h1 : pascal N (i + j) ≤ 2 ^ N := pascal_le_two_pow N (i + j)
    have h2 : pascal (i + j) i ≤ 2 ^ (i + j) := pascal_le_two_pow (i + j) i
    have h3 : 2 ^ N * 2 ^ (i + j) ≤ 2 ^ 84 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ 84 < R := by unfold R; exact Nat.pow_lt_pow_right (by decide) (by decide)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (Nat.lt_of_le_of_lt h3 h4)
  · rw [if_neg (fun h => hN h.1)]

/-! ### 3.1 Univariate 7-scalar `step7` and `fastPolyCoef_eq` -/

def step7 (wt : Nat) (c : List Nat) : List Nat :=
  let c0 := c.getD 0 0; let c1 := c.getD 1 0; let c2 := c.getD 2 0
  let c3 := c.getD 3 0; let c4 := c.getD 4 0; let c5 := c.getD 5 0; let c6 := c.getD 6 0
  [c0, c1 + wt * c0, c2 + wt * c1, c3 + wt * c2, c4 + wt * c3, c5 + wt * c4, c6 + wt * c5]

private theorem step7_getD (wt : Nat) (c : List Nat) (f : Nat → Nat)
    (hf : ∀ i ≤ 6, c.getD i 0 = f i) :
    ∀ i ≤ 6, (step7 wt c).getD i 0 = stepN wt f i := by
  intro i hi
  have h0 := hf 0 (by omega); have h1 := hf 1 (by omega); have h2 := hf 2 (by omega)
  have h3 := hf 3 (by omega); have h4 := hf 4 (by omega); have h5 := hf 5 (by omega)
  have h6 := hf 6 (by omega)
  match i with
  | 0 => simp [step7, stepN, h0]
  | 1 => simp [step7, stepN, h0, h1]
  | 2 => simp [step7, stepN, h1, h2]
  | 3 => simp [step7, stepN, h2, h3]
  | 4 => simp [step7, stepN, h3, h4]
  | 5 => simp [step7, stepN, h4, h5]
  | 6 => simp [step7, stepN, h5, h6]

private theorem iter_step7_getD (wt k : Nat) (c : List Nat) (f : Nat → Nat)
    (hf : ∀ i ≤ 6, c.getD i 0 = f i) :
    ∀ i ≤ 6, (Nat.iterate (step7 wt) k c).getD i 0 = Nat.iterate (stepN wt) k f i := by
  induction k generalizing c f with
  | zero => exact hf
  | succ k ih =>
    intro i hi
    rw [Nat.iterate_succ_apply, Nat.iterate_succ_apply]
    exact ih (step7 wt c) (stepN wt f) (step7_getD wt c f hf) i hi

private def conv2D (beta alpha : Nat → Nat) (a c : Nat) : Nat :=
  summ (fun r => beta r * alphaPoly alpha a (c - r)) (c + 1)

private theorem conv2D_unit (alpha : Nat → Nat) (a c : Nat) :
    conv2D unitF alpha a c = alphaPoly alpha a c := by
  unfold conv2D
  have h : ∀ n, summ (fun r => unitF r * alphaPoly alpha a (c - r)) (n + 1) =
      alphaPoly alpha a c := by
    intro n
    induction n with
    | zero => simp [summ, unitF]
    | succ n ih => simp [summ, unitF, ih]
  exact h c

private theorem conv2D_step (beta alpha : Nat → Nat) (w a c : Nat) :
    conv2D (stepN w beta) alpha a c =
      conv2D beta alpha a c + if c = 0 then 0 else w * conv2D beta alpha a (c - 1) := by
  unfold conv2D stepN
  have hsplit : summ (fun r => (beta r + if r = 0 then 0 else w * beta (r - 1)) *
      alphaPoly alpha a (c - r)) (c + 1) =
      summ (fun r => beta r * alphaPoly alpha a (c - r)) (c + 1) +
      summ (fun r => (if r = 0 then 0 else w * beta (r - 1)) * alphaPoly alpha a (c - r)) (c + 1) := by
    rw [← summ_add]
    exact summ_congr fun r _ => Nat.add_mul _ _ _
  rw [hsplit]
  congr 1
  cases c with
  | zero => simp [summ]
  | succ c =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [← summ_mul_left,
      ← summ_shift_one (fun r => w * (beta r * alphaPoly alpha a (c - r))) (c + 1)]
    refine summ_congr fun r _ => ?_
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub,
        Nat.mul_assoc]

private theorem eval2D_conv_pow_Y (beta alpha : Nat → Nat) (A C w k : Nat)
    (hbeta : ∀ r > C, beta r = 0) (halpha : ∀ m > A, alpha m = 0) :
    eval2D (conv2D beta alpha) A (A + C) * (1 + w * R ^ 29) ^ k =
      eval2D (conv2D (Nat.iterate (stepN w) k beta) alpha) A (A + C + k) := by
  induction k generalizing beta C with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hzero : ∀ a ≤ A, conv2D beta alpha a (A + C + 1) = 0 := by
      intro a ha
      unfold conv2D
      rw [← summ_zero (A + C + 2)]
      refine summ_congr fun r hr => ?_
      by_cases hrc : r > C
      · rw [hbeta r hrc, Nat.zero_mul]
      · unfold alphaPoly
        rw [halpha (a + (A + C + 1 - r)) (by omega), Nat.zero_mul, Nat.mul_zero]
    rw [eval2D_mul_Y (conv2D beta alpha) A (A + C) w hzero]
    have hstep : eval2D (fun a c => conv2D beta alpha a c +
        if c = 0 then 0 else w * conv2D beta alpha a (c - 1)) A (A + C + 1) =
        eval2D (conv2D (stepN w beta) alpha) A (A + (C + 1)) := by
      rw [show A + C + 1 = A + (C + 1) by omega]
      unfold eval2D
      refine summ_congr fun c _ => summ_congr fun a _ => by rw [conv2D_step]
    rw [hstep]
    have hbeta' : ∀ r > C + 1, stepN w beta r = 0 := by
      intro r hr; unfold stepN
      rw [hbeta r (by omega), if_neg (by omega), hbeta (r - 1) (by omega), Nat.mul_zero]
    rw [ih (stepN w beta) (C + 1) hbeta',
      (Nat.iterate_succ_apply (stepN w) k beta).symm, show A + (C + 1) + k = A + C + (k + 1) by omega]

def fastPolyCoef (n y z ty tz p D a c : Nat) : Nat :=
  if ty ≤ y ∧ tz ≤ z ∧ n + y + z ≤ 28 ∧ p ≤ 2048 ∧ D ≤ 131072 * 63 ∧ a + c ≤ 6 then
    let alpha := Nat.iterate (step7 p) n
      (Nat.iterate (step7 (D / 1024)) tz (Nat.iterate (step7 (D / 2048)) (z - tz) [1,0,0,0,0,0,0]))
    let beta := Nat.iterate (step7 (D / 1024)) ty
      (Nat.iterate (step7 (D / 2048)) (y - ty) [1,0,0,0,0,0,0])
    summ (fun r => beta.getD r 0 * alpha.getD (a + c - r) 0 * choose (a + c - r) a) (c + 1)
  else coef (poly n y z ty tz p D) a c

theorem fastPolyCoef_eq (n y z ty tz p D a c : Nat) :
    fastPolyCoef n y z ty tz p D a c = coef (poly n y z ty tz p D) a c := by
  unfold fastPolyCoef
  by_cases hdom : ty ≤ y ∧ tz ≤ z ∧ n + y + z ≤ 28 ∧ p ≤ 2048 ∧ D ≤ 131072 * 63 ∧ a + c ≤ 6
  · rw [if_pos hdom]
    rcases hdom with ⟨hty, htz, htot, hp, hD, hac⟩
    let d1 := D / 2048
    let d2 := D / 1024
    let a1 := Nat.iterate (stepN d1) (z - tz) unitF
    let a2 := Nat.iterate (stepN d2) tz a1
    let a3 := Nat.iterate (stepN p) n a2
    let b1 := Nat.iterate (stepN d1) (y - ty) unitF
    let b2 := Nat.iterate (stepN d2) ty b1
    have hunit_supp : ∀ m > 0, unitF m = 0 := fun m hm => by cases m <;> simp [unitF] at hm ⊢
    have hiter_supp : ∀ w k M f, (∀ m > M, f m = 0) →
        ∀ m > M + k, Nat.iterate (stepN w) k f m = 0 := by
      intro w k M f hf
      induction k generalizing M f with
      | zero => simpa using hf
      | succ k ih =>
        intro m hm
        rw [Nat.iterate_succ_apply]
        have hf' : ∀ r > M + 1, stepN w f r = 0 := by
          intro r hr; unfold stepN
          rw [hf r (by omega), if_neg (by omega), hf (r - 1) (by omega), Nat.mul_zero]
        exact ih (M + 1) (stepN w f) hf' m (by omega)
    have ha1_supp : ∀ m > z - tz, a1 m = 0 := by
      simpa [a1] using hiter_supp d1 (z - tz) 0 unitF hunit_supp
    have ha2_supp : ∀ m > z, a2 m = 0 := by
      have h := hiter_supp d2 tz (z - tz) a1 ha1_supp
      have : z - tz + tz = z := by omega
      simpa [a2, this] using h
    have ha3_supp : ∀ m > z + n, a3 m = 0 := by
      simpa [a3] using hiter_supp p n z a2 ha2_supp
    have hb1_supp : ∀ m > y - ty, b1 m = 0 := by
      simpa [b1] using hiter_supp d1 (y - ty) 0 unitF hunit_supp
    have hA_eq : pair d1 ^ (z - tz) * pair d2 ^ tz * pair p ^ n =
        eval2D (alphaPoly a3) (z + n) (z + n) := by
      have h1 := eval2D_alpha_pow_pair unitF 0 d1 (z - tz) hunit_supp
      rw [eval2D_unit, Nat.one_mul, Nat.zero_add] at h1
      have h2 := eval2D_alpha_pow_pair a1 (z - tz) d2 tz ha1_supp
      rw [show z - tz + tz = z by omega] at h2
      have h3 := eval2D_alpha_pow_pair a2 z p n ha2_supp
      rw [h1, h2, h3]
    have hpoly_eq : poly n y z ty tz p D = eval2D (conv2D b2 a3) (z + n) (z + n + y) := by
      unfold poly
      have hcomm : (1 + d1 * R ^ 29) ^ (y - ty) * (1 + d2 * R ^ 29) ^ ty *
          pair d1 ^ (z - tz) * pair d2 ^ tz * pair p ^ n =
          (pair d1 ^ (z - tz) * pair d2 ^ tz * pair p ^ n) *
          (1 + d1 * R ^ 29) ^ (y - ty) * (1 + d2 * R ^ 29) ^ ty := by
        ac_rfl
      change (1 + d1 * R ^ 29) ^ (y - ty) * (1 + d2 * R ^ 29) ^ ty *
          pair d1 ^ (z - tz) * pair d2 ^ tz * pair p ^ n = _
      rw [hcomm, hA_eq]
      have hconv0 : eval2D (alphaPoly a3) (z + n) (z + n) =
          eval2D (conv2D unitF a3) (z + n) ((z + n) + 0) := by
        rw [Nat.add_zero]
        unfold eval2D
        exact summ_congr fun c _ => summ_congr fun a _ => by rw [conv2D_unit]
      rw [hconv0]
      have hy1 := eval2D_conv_pow_Y unitF a3 (z + n) 0 d1 (y - ty) hunit_supp ha3_supp
      rw [Nat.add_zero] at hy1
      rw [hy1]
      have hy2 := eval2D_conv_pow_Y b1 a3 (z + n) (y - ty) d2 ty hb1_supp ha3_supp
      rw [hy2, show z + n + (y - ty) + ty = z + n + y by omega]
    have hRbound : ∀ i ≤ z + n, ∀ j ≤ z + n + y, conv2D b2 a3 i j < R := by
      intro i hi j hj
      have huB : ∀ m, unitF m ≤ 1 := fun m => by cases m <;> simp [unitF]
      have ha1B : ∀ m, a1 m ≤ (1 + 8064) ^ (z - tz) * 1 := fun m =>
        (iter_stepN_bound d1 1 (z - tz) unitF huB m).trans
          (Nat.mul_le_mul_right 1 (Nat.pow_le_pow_left (by omega) _))
      have ha2B : ∀ m, a2 m ≤ (1 + 8064) ^ z := by
        intro m
        have h := iter_stepN_bound d2 ((1 + 8064) ^ (z - tz) * 1) tz a1 ha1B m
        rw [Nat.mul_one] at h
        refine h.trans ?_
        have := Nat.mul_le_mul_right ((1 + 8064) ^ (z - tz))
          (Nat.pow_le_pow_left (by omega : 1 + d2 ≤ 1 + 8064) tz)
        rw [← Nat.pow_add, show tz + (z - tz) = z by omega] at this
        exact this
      have ha3B : ∀ m, a3 m ≤ (1 + 8064) ^ (z + n) := by
        intro m
        have h := iter_stepN_bound p ((1 + 8064) ^ z) n a2 ha2B m
        refine h.trans ?_
        have := Nat.mul_le_mul_right ((1 + 8064) ^ z)
          (Nat.pow_le_pow_left (by omega : 1 + p ≤ 1 + 8064) n)
        rw [← Nat.pow_add, Nat.add_comm n z] at this
        exact this
      have hb1B : ∀ m, b1 m ≤ (1 + 8064) ^ (y - ty) * 1 := fun m =>
        (iter_stepN_bound d1 1 (y - ty) unitF huB m).trans
          (Nat.mul_le_mul_right 1 (Nat.pow_le_pow_left (by omega) _))
      have hb2B : ∀ m, b2 m ≤ (1 + 8064) ^ y := by
        intro m
        have h := iter_stepN_bound d2 ((1 + 8064) ^ (y - ty) * 1) ty b1 hb1B m
        rw [Nat.mul_one] at h
        refine h.trans ?_
        have := Nat.mul_le_mul_right ((1 + 8064) ^ (y - ty))
          (Nat.pow_le_pow_left (by omega : 1 + d2 ≤ 1 + 8064) ty)
        rw [← Nat.pow_add, show ty + (y - ty) = y by omega] at this
        exact this
      unfold conv2D alphaPoly
      have hterm : ∀ r < j + 1,
          b2 r * (a3 (i + (j - r)) * pascal (i + (j - r)) i) ≤
            (1 + 8064) ^ 28 * 2 ^ 56 := by
        intro r hr
        have hcp : pascal (i + (j - r)) i ≤ 2 ^ 56 :=
          (pascal_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
        calc
          b2 r * (a3 (i + (j - r)) * pascal (i + (j - r)) i)
              = (b2 r * a3 (i + (j - r))) * pascal (i + (j - r)) i := (Nat.mul_assoc _ _ _).symm
          _ ≤ ((1 + 8064) ^ y * (1 + 8064) ^ (z + n)) * 2 ^ 56 :=
                Nat.mul_le_mul (Nat.mul_le_mul (hb2B r) (ha3B _)) hcp
          _ ≤ (1 + 8064) ^ 28 * 2 ^ 56 := by
                rw [← Nat.pow_add]
                exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      have hsum : ∀ m, (∀ r < m, b2 r * (a3 (i + (j - r)) * pascal (i + (j - r)) i) ≤
            (1 + 8064) ^ 28 * 2 ^ 56) →
          summ (fun r => b2 r * (a3 (i + (j - r)) * pascal (i + (j - r)) i)) m ≤
            m * ((1 + 8064) ^ 28 * 2 ^ 56) := by
        intro m hm
        induction m with
        | zero => simp [summ]
        | succ m ihm =>
          simp only [summ, Nat.succ_mul]
          exact Nat.add_le_add (ihm fun r hr => hm r (by omega)) (hm m (by omega))
      have hfin : (j + 1) * ((1 + 8064) ^ 28 * 2 ^ 56) ≤ 29 * ((1 + 8064) ^ 28 * 2 ^ 56) :=
        Nat.mul_le_mul_right _ (by omega)
      have hlt : 29 * ((1 + 8064) ^ 28 * 2 ^ 56) < R := by
        have h1 : 1 + 8064 ≤ 2 ^ 13 := by decide
        have h2 : (1 + 8064) ^ 28 ≤ (2 ^ 13) ^ 28 := Nat.pow_le_pow_left h1 28
        rw [← Nat.pow_mul] at h2
        have h3 : 29 < 2 ^ 5 := by decide
        have hpos : 0 < 2 ^ (13 * 28) * 2 ^ 56 :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        have h4 : 29 * ((1 + 8064) ^ 28 * 2 ^ 56) < 2 ^ 5 * (2 ^ (13 * 28) * 2 ^ 56) :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 29 (Nat.mul_le_mul_right _ h2))
            (Nat.mul_lt_mul_of_pos_right h3 hpos)
        have h5 : 2 ^ 5 * (2 ^ (13 * 28) * 2 ^ 56) < R := by
          rw [← Nat.pow_add, ← Nat.pow_add, R]
          exact Nat.pow_lt_pow_right (by decide) (by decide)
        exact Nat.lt_trans h4 h5
      exact Nat.lt_of_le_of_lt ((hsum (j + 1) hterm).trans hfin) hlt
    have hget0 : ∀ i ≤ 6, ([1, 0, 0, 0, 0, 0, 0] : List Nat).getD i 0 = unitF i := by
      intro i hi
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    have hga1 := iter_step7_getD d1 (z - tz) _ unitF hget0
    have hga2 := iter_step7_getD d2 tz _ a1 hga1
    have hga3 := iter_step7_getD p n _ a2 hga2
    have hgb1 := iter_step7_getD d1 (y - ty) _ unitF hget0
    have hgb2 := iter_step7_getD d2 ty _ b1 hgb1
    by_cases hbounds : a ≤ z + n ∧ c ≤ z + n + y
    · rw [hpoly_eq, coef_eval2D (by omega) hRbound hbounds.1 hbounds.2]
      unfold conv2D alphaPoly
      refine summ_congr fun r hr => ?_
      rw [hgb2 r (by omega), hga3 (a + c - r) (by omega), choose_eq_pascal,
        show a + (c - r) = a + c - r by omega, Nat.mul_assoc]
    · have hzero_lhs : summ (fun r => (Nat.iterate (step7 d2) ty
          (Nat.iterate (step7 d1) (y - ty) [1,0,0,0,0,0,0])).getD r 0 *
          (Nat.iterate (step7 p) n (Nat.iterate (step7 d2) tz
            (Nat.iterate (step7 d1) (z - tz) [1,0,0,0,0,0,0]))).getD (a + c - r) 0 *
          choose (a + c - r) a) (c + 1) = 0 := by
        rw [← summ_zero (c + 1)]
        refine summ_congr fun r hr => ?_
        rw [hgb2 r (by omega), hga3 (a + c - r) (by omega)]
        by_cases h1 : a > z + n
        · by_cases h2 : a + c - r > z + n
          · rw [ha3_supp _ h2, Nat.mul_zero, Nat.zero_mul]
          · rw [choose_eq_pascal, pascal_eq_zero_of_lt (by omega), Nat.mul_zero]
        · have h2 : c > z + n + y := by omega
          by_cases hr' : r > y
          · have hb2_supp : ∀ m > y, b2 m = 0 := by
              have h := hiter_supp d2 ty (y - ty) b1 hb1_supp
              have : y - ty + ty = y := by omega
              simpa [b2, this] using h
            rw [hb2_supp r hr', Nat.zero_mul, Nat.zero_mul]
          · rw [ha3_supp (a + c - r) (by omega), Nat.mul_zero, Nat.zero_mul]
      have hzero_rhs : coef (poly n y z ty tz p D) a c = 0 := by
        rw [hpoly_eq]
        unfold coef
        rw [eval2D_eq_eval1R _ (z + n) (z + n + y) (by omega)]
        by_cases hk : a + 29 * c < 29 * (z + n + y + 1)
        · have hQ : ∀ idx < 29 * (z + n + y + 1),
              (if idx % 29 ≤ z + n then conv2D b2 a3 (idx % 29) (idx / 29) else 0) < R := by
            intro idx hidx
            by_cases h : idx % 29 ≤ z + n
            · rw [if_pos h]; exact hRbound _ h _ (by omega)
            · rw [if_neg h]; exact R_pos
          rw [coef_eval1R hQ hk]
          have hmod : (a + 29 * c) % 29 = a := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, if_neg (by omega)]
        · rw [Nat.shiftRight_eq_div_pow, show 2 ^ (720 * (a + 29 * c)) = R ^ (a + 29 * c) by
            rw [R, ← Nat.pow_mul]]
          have hlt : eval1R (fun idx => if idx % 29 ≤ z + n then
              conv2D b2 a3 (idx % 29) (idx / 29) else 0) (29 * (z + n + y + 1)) <
              R ^ (a + 29 * c) := by
            refine Nat.lt_of_lt_of_le (eval1R_lt ?_) (Nat.pow_le_pow_right R_pos (by omega))
            intro idx hidx
            by_cases h : idx % 29 ≤ z + n
            · rw [if_pos h]; exact hRbound _ h _ (by omega)
            · rw [if_neg h]; exact R_pos
          rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      exact hzero_lhs.trans hzero_rhs.symm
  · rw [if_neg hdom]

/-! ## 4. `C3a` fast `broad` and `certifyBroadFast` -/

def broadAtFast (u q j k : Nat) (uBank : SBank Nat) : Nat :=
  let s := start u j
  let N := q - k
  summ (fun c => summ (fun a =>
    if blocked s a c then 0 else
    ceil (trinom N a c * plainTail (shape j) s k a c uBank.get) (2048 ^ (a + c)))
      (if s ≥ 2 then 1 else N - c + 1)) (if s = 4 then 1 else N + 1)

private theorem plainTail_congr (b s k a c : Nat) {U V : Nat → Nat}
    (h : ∀ i ≤ k + a + c, U i = V i) :
    plainTail b s k a c U = plainTail b s k a c V := by
  unfold plainTail
  congr 1
  exact summ_congr fun i hi => by rw [h i (by omega)]

private theorem broadAtFast_eq (u q j k : Nat) (U : Nat → Nat) (uBank : SBank Nat)
    (hq : q < 32) (hk : k ≤ q) (hU : ∀ i < 32, uBank.get i = U i) :
    broadAtFast u q j k uBank = broad u q j k (memo U) := by
  unfold broadAtFast broad
  refine summ_congr fun c hc => summ_congr fun a ha => ?_
  by_cases hbl : blocked (start u j) a c
  · simp [hbl]
  · simp only [hbl, Bool.false_eq_true, ↓reduceIte]
    have hac : a + c ≤ q - k := by split at hc <;> split at ha <;> omega
    rw [trinom_eq (q - k) a c hac]
    congr 2
    exact plainTail_congr _ _ _ _ _ fun i hi => by rw [hU i (by omega), memo_eq]

def checkBroadFast (u q j : Nat) (U : Nat → Nat) (zTree : Tree) : Bool :=
  if q < 32 then
    withStrict forceNat (buildStrict forceNat U 5 0 1) fun uBank =>
      Tree.test (fun k => if k ≤ q then broadAtFast u q j k uBank else broad u q j k (memo U)) zTree
  else
    Tree.test (fun k => broad u q j k (memo U)) zTree

theorem certifyBroadFast (u q d : Nat) (U : Nat → Nat) (zTree : Tree)
    (hU : U = uniform u q d)
    (ht : checkBroadFast u q (10 - d) U zTree = true) :
    Tree.read (fun k => broad u q (10 - d) k (memo U)) zTree = uniform u q (d + 1) := by
  have htest : Tree.test (fun k => broad u q (10 - d) k (memo U)) zTree = true := by
    unfold checkBroadFast at ht
    by_cases hq : q < 32
    · rw [if_pos hq, withStrict_eq forceNat forceNat_eq] at ht
      rw [← ht]
      refine tree_test_congr zTree fun k => ?_
      by_cases hk : k ≤ q
      · rw [if_pos hk]
        exact (broadAtFast_eq u q (10 - d) k U _ hq hk
          (fun i hi => buildStrict_get0 forceNat forceNat_eq U 5 i hi)).symm
      · rw [if_neg hk]
    · rw [if_neg hq] at ht
      exact ht
  exact cached _ _ zTree htest (by rw [hU]; rfl)

/-! ## 5. `C3c` prefix-record flat/zero/many arithmetic (`evalGroupFromRec_eq`) -/

structure StageItem where
  isScalar : Bool
  sc : Nat
  A : Nat
  C : Nat
  G : Nat
  exc : Nat
  M : Nat
  deriving Inhabited

def forceItem {β : Type} (it : StageItem) (k : StageItem → β) : β :=
  match it with
  | ⟨isS, sc, a, c, g, e, m⟩ =>
    canon sc fun sc' => canon a fun a' => canon c fun c' =>
    canon g fun g' => canon e fun e' => canon m fun m' =>
      k ⟨isS, sc', a', c', g', e', m'⟩

private theorem forceItem_eq {β : Type} (it : StageItem) (k : StageItem → β) :
    forceItem it k = k it := by
  rcases it with ⟨isS, sc, a, c, g, e, m⟩
  simp [forceItem, canon_eq]

structure PrefixRec where
  valid : Bool
  D : Nat
  Z : Nat
  H : Nat
  O : Nat
  L : Nat
  J : Nat
  V : Nat
  deriving Inhabited

def forcePrefix {β : Type} (r : PrefixRec) (k : PrefixRec → β) : β :=
  match r with
  | ⟨v, d, z, h, o, l, j, vp⟩ =>
    canon d fun d' => canon z fun z' => canon h fun h' =>
    canon o fun o' => canon l fun l' => canon j fun j' =>
    canon vp fun vp' => k ⟨v, d', z', h', o', l', j', vp'⟩

private theorem forcePrefix_eq {β : Type} (r : PrefixRec) (k : PrefixRec → β) :
    forcePrefix r k = k r := by
  rcases r with ⟨v, d, z, h, o, l, j, vp⟩
  simp [forcePrefix, canon_eq]

def forcePrefixBank {β : Type} (b : SBank PrefixRec) (k : SBank PrefixRec → β) : β :=
  withStrict forcePrefix b k

private theorem forcePrefixBank_eq {β : Type} (b : SBank PrefixRec) (k : SBank PrefixRec → β) :
    forcePrefixBank b k = k b :=
  withStrict_eq forcePrefix forcePrefix_eq b k

def maskFlat11 : Nat :=
  summ (fun i => (S - 1) * (S * S) ^ i) 11

private theorem S_pos : 0 < S := Nat.pow_pos (by decide : 0 < 2)

private theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hik : i < k
  · rw [if_pos hik]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, show i + (k - i) = k by omega]
    have hdvd : 2 ∣ 2 ^ (k - i) := by
      rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      have hrew : b * 2 ^ k = (b * 2 ^ (k - i)) * 2 ^ i := by
        rw [hpow, Nat.mul_comm (2 ^ i), ← Nat.mul_assoc]
      rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    rw [hdiv]
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  · rw [if_neg hik]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, show k + (i - k) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem land_add_mul_two_pow {a b c d k : Nat} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (a + b * 2 ^ k) &&& (c + d * 2 ^ k) = (a &&& c) + (b &&& d) * 2 ^ k := by
  have hac : a &&& c < 2 ^ k := Nat.lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_add_mul_two_pow ha, testBit_add_mul_two_pow hc,
    testBit_add_mul_two_pow hac]
  by_cases hik : i < k <;> simp [hik, Nat.testBit_and]

private theorem summ_shift_pow (f : Nat → Nat) (B k : Nat) :
    summ (fun i => f i * B ^ i) (k + 1) =
      f 0 + summ (fun i => f (i + 1) * B ^ i) k * B := by
  induction k with
  | zero => simp [summ]
  | succ k ih =>
    simp only [summ, ih, Nat.add_mul, Nat.add_assoc]
    congr 1
    rw [Nat.mul_assoc, ← Nat.pow_succ]

private theorem land_maskFlat {x : Nat → Nat} {m M : Nat} (hm : m ≤ M)
    (hx : ∀ i < m, x i < S * S) :
    (summ (fun i => x i * (S * S) ^ i) m &&& summ (fun i => (S - 1) * (S * S) ^ i) M) =
      summ (fun i => (x i % S) * (S * S) ^ i) m := by
  have hSS : S * S = 2 ^ 384 := by unfold S; rw [← Nat.pow_add]
  have hSlt : S - 1 < 2 ^ 384 := by
    rw [← hSS]
    have h1 : S ≤ S * S := Nat.le_mul_of_pos_right S S_pos
    omega
  induction m generalizing M x with
  | zero => simp [summ]
  | succ m ih =>
    cases M with
    | zero => omega
    | succ M =>
      rw [summ_shift_pow x (S * S) m, summ_shift_pow (fun _ => S - 1) (S * S) M,
        summ_shift_pow (fun i => x i % S) (S * S) m, hSS]
      rw [land_add_mul_two_pow (by rw [← hSS]; exact hx 0 (by omega)) hSlt]
      congr 1
      · unfold S; exact Nat.and_two_pow_sub_one_eq_mod (x 0) 192
      · rw [← hSS]
        exact congrArg (· * (S * S))
          (ih (x := fun i => x (i + 1)) (by omega) (fun i hi => hx (i + 1) (by omega)))

private theorem mod_SS_sub_one (e : Nat → Nat) (n : Nat) :
    summ (fun i => e i * (S * S) ^ i) n % (S * S - 1) = summ e n % (S * S - 1) := by
  have hge : 2 ≤ S * S := by
    have : 2 ≤ S := by unfold S; exact Nat.le_self_pow (by decide) 2
    exact Nat.le_trans this (Nat.le_mul_of_pos_right S S_pos)
  have hmod1 : (S * S) % (S * S - 1) = 1 := by
    have h1 : S * S = 1 + 1 * (S * S - 1) := by omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hpow1 : ∀ i, (S * S) ^ i % (S * S - 1) = 1 := by
    intro i
    induction i with
    | zero => exact Nat.mod_eq_of_lt (by omega)
    | succ i ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, hmod1, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  induction n with
  | zero => simp [summ]
  | succ n ih =>
    simp only [summ]
    rw [Nat.add_mod, ih, Nat.mul_mod, hpow1 n, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]

private theorem summ_e_lt_SS_sub_one {e : Nat → Nat} {n : Nat} (hn : n ≤ 11)
    (he : ∀ i < n, e i < S) :
    summ e n < S * S - 1 := by
  have hle : summ e n ≤ n * S := by
    induction n with
    | zero => simp [summ]
    | succ n ih =>
      simp only [summ, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega) (fun i hi => he i (by omega)))
        (Nat.le_of_lt (he n (by omega)))
  have h11 : 11 * S < S * S - 1 := by
    have h12 : 12 ≤ S := by
      have : 2 ^ 4 ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) (by decide)
      unfold S; omega
    have hm : 12 * S ≤ S * S := Nat.mul_le_mul_right S h12
    have : 1 ≤ S := S_pos
    omega
  exact Nat.lt_of_le_of_lt (hle.trans (Nat.mul_le_mul_right S hn)) h11

private theorem ceil_mul_S_eq (m d : Nat) :
    let e := ((m % S) * ((S - d % S) % S)) % S
    ceil (d * m) S = (m * d + e) / S ∧ S ∣ (m * d + e) := by
  intro e
  have hS : 0 < S := S_pos
  have he_lt : e < S := Nat.mod_lt _ hS
  have hdvd : S ∣ (m * d + e) := by
    apply Nat.dvd_of_mod_eq_zero
    have hmod_sum : (d % S + (S - d % S) % S) % S = 0 := by
      by_cases h0 : d % S = 0
      · simp [h0]
      · have hlt : d % S < S := Nat.mod_lt d hS
        have hsub : S - d % S < S := by omega
        rw [Nat.mod_eq_of_lt hsub, show d % S + (S - d % S) = S by omega, Nat.mod_self]
    have : (m * d + e) % S = ((m % S) * (d % S + (S - d % S) % S)) % S := by
      rw [Nat.add_mod, Nat.mul_mod m d, show e % S = ((m % S) * ((S - d % S) % S)) % S from
        Nat.mod_mod _ S, ← Nat.add_mod, ← Nat.mul_add]
    rw [this, Nat.mul_mod, hmod_sum, Nat.mul_zero, Nat.zero_mod]
  refine ⟨?_, hdvd⟩
  obtain ⟨q, hq⟩ := hdvd
  unfold ceil
  rw [Nat.mul_comm d m, hq]
  have h1 : S * q / S = q := Nat.mul_div_right q hS
  have h2 : (m * d + (S - 1)) / S = q := by
    have hle1 : S * q ≤ m * d + (S - 1) := by omega
    have hlt2 : m * d + (S - 1) < S * (q + 1) := by rw [Nat.mul_succ]; omega
    exact Nat.div_eq_of_lt_le hle1 hlt2
  rw [h1, h2]

private theorem ceil_mul_two_eq (m h : Nat) :
    ceil (m * h) 2 = (m * h + (m % 2) * (h % 2)) / 2 ∧ 2 ∣ (m * h + (m % 2) * (h % 2)) := by
  have hm : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
  have hh : h = 2 * (h / 2) + h % 2 := (Nat.div_add_mod h 2).symm
  have hm2 : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  have hh2 : h % 2 = 0 ∨ h % 2 = 1 := Nat.mod_two_eq_zero_or_one h
  unfold ceil
  rcases hm2 with hm0 | hm1 <;> rcases hh2 with hh0 | hh1
  · rw [hm0, hh0] at hm hh ⊢
    refine ⟨by omega, ⟨2 * (m / 2) * (h / 2), by rw [hm, hh]; omega⟩⟩
  · rw [hm0, hh1] at hm hh ⊢
    refine ⟨by omega, ⟨(m / 2) * (2 * (h / 2) + 1), by rw [hm, hh]; omega⟩⟩
  · rw [hm1, hh0] at hm hh ⊢
    refine ⟨by omega, ⟨(2 * (m / 2) + 1) * (h / 2), by rw [hm, hh]; omega⟩⟩
  · rw [hm1, hh1] at hm hh ⊢
    have hprod : m * h = 2 * (2 * (m / 2) * (h / 2) + m / 2 + h / 2) + 1 := by
      rw [hm, hh]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    refine ⟨by omega, ⟨2 * (m / 2) * (h / 2) + m / 2 + h / 2 + 1, by omega⟩⟩

def makeStageItem (b s k a c i : Nat) : StageItem :=
  if k + a + c ≥ 7 ∨ k = 0 ∨ i = 0 then
    ⟨true, scalar b s k a c i, 0, 0, 0, 0, 0⟩
  else
    let A := row b s 0 k a c i
    let C := row b s 2 k a c i - A
    let G := mass b s k a c i
    let exc := excess b s k a c i
    let M := summ (fun r => (C >>> (W * r)) % B) 12
    ⟨false, 0, A, C, G, exc, M⟩

def itemIdx (k a c i : Nat) : Nat := ((k * 8 + a) * 8 + c) * 8 + i

def buildStageItems (b s : Nat) : SBank StageItem :=
  buildStrict forceItem (fun idx =>
    let i := idx % 8
    let r1 := idx / 8
    let c := r1 % 8
    let r2 := r1 / 8
    let a := r2 % 8
    let k := r2 / 8
    if k = 0 ∨ i = 0 ∨ k + a + c ≥ 7 ∨ i > k + a + c ∨ blocked s a c then default
    else makeStageItem b s k a c i) 12 0 1

private theorem buildStageItems_get (b s k a c i : Nat)
    (hk0 : k ≠ 0) (hi0 : i ≠ 0) (ht : k + a + c < 7) (hi : i ≤ k + a + c)
    (hbl : blocked s a c = false) :
    (buildStageItems b s).get (itemIdx k a c i) = makeStageItem b s k a c i := by
  unfold buildStageItems itemIdx
  have hlt : ((k * 8 + a) * 8 + c) * 8 + i < 2 ^ 12 := by omega
  rw [buildStrict_get0 forceItem forceItem_eq _ 12 _ hlt]
  have h1 : (((k * 8 + a) * 8 + c) * 8 + i) % 8 = i := by omega
  have h2 : (((k * 8 + a) * 8 + c) * 8 + i) / 8 = (k * 8 + a) * 8 + c := by omega
  have h3 : ((k * 8 + a) * 8 + c) % 8 = c := by omega
  have h4 : ((k * 8 + a) * 8 + c) / 8 = k * 8 + a := by omega
  have h5 : (k * 8 + a) % 8 = a := by omega
  have h6 : (k * 8 + a) / 8 = k := by omega
  simp only [h1, h2, h3, h4, h5, h6, hbl]
  rw [if_neg (by omega)]

def edgeParts (it : StageItem) (j k a c i : Nat) (f : Nat → Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  let w := f 0
  let val := w % B
  if k + a + c ≥ 7 ∨ k = 0 ∨ i = 0 then (it.sc * val, 0, 0, 0, 0)
  else
    let n := 18 - a - c
    let v := padded w
    if it.C = 0 ∨ j < 8 then
      (it.exc * val, it.G * val, 0, lane (n + 1) (it.A * B + it.C) v, 0)
    else
      let other := f (if j < 10 then 1 else 0)
      (it.exc * val, (it.G - it.M) * val, it.M * (other % B),
       lane n it.A v, lane (n + 1) it.C (padded other))

private theorem edge_eq_parts (j b s k a c i m : Nat) (f : Nat → Nat) :
    let (di, zi, hi, li, ji) := edgeParts (makeStageItem b s k a c i) j k a c i f
    edge j b s k a c i m f =
      ⟨ceil (di * m) S, m * zi + ceil (m * hi) 2, m * li + ceil m 2 * ji⟩ := by
  dsimp only
  unfold edge edgeParts makeStageItem
  by_cases hsc : k + a + c ≥ 7 ∨ k = 0 ∨ i = 0
  · simp only [hsc, ↓reduceIte, Nat.mul_zero, ceil, Nat.zero_add, Nat.zero_div]
    congr 1; congr 1; ac_rfl
  · simp only [hsc, ↓reduceIte]
    by_cases hC : row b s 2 k a c i - row b s 0 k a c i = 0 ∨ j < 8
    · simp only [hC, ↓reduceIte, Nat.mul_zero, ceil, Nat.zero_add, Nat.zero_div, Nat.add_zero]
      refine congrArg₂ (fun x y => Triple.mk x y _) ?_ ?_
      · congr 1; ac_rfl
      · ac_rfl
    · simp only [hC, ↓reduceIte]
      refine Triple.mk.injEq .. |>.mpr ⟨?_, ?_, ?_⟩
      · congr 1; ac_rfl
      · rw [Nat.mul_assoc, Nat.mul_assoc]
      · rfl

def buildPrefixRec (items : SBank StageItem) (j b s k a c x rem tx tz : Nat)
    (F : Nat → Nat) : PrefixRec :=
  let t := k + a + c
  let rec loop : Nat → PrefixRec
    | 0 => ⟨true, 0, 0, 0, 0, 0, 0, 0⟩
    | i' + 1 =>
        let acc := loop i'
        let f := fun h => F (tagKey i' (t - i') x rem h tx tz)
        let it :=
          if t ≥ 7 ∨ k = 0 ∨ i' = 0 then ⟨true, scalar b s k a c i', 0, 0, 0, 0, 0⟩
          else items.get (itemIdx k a c i')
        let (di, zi, hi, li, ji) := edgeParts it j k a c i' f
        let vi := (S - (di % S)) % S
        ⟨true, acc.D + di, acc.Z + zi, acc.H + hi, acc.O + (hi % 2),
         acc.L + li, acc.J + ji, acc.V + vi * (S * S) ^ i'⟩
  loop (t + 1)

def evalGroupFromRec (r : PrefixRec) (m : Nat) : Triple :=
  let eCorr := (((m % S) * r.V) &&& maskFlat11) % (S * S - 1)
  ⟨(m * r.D + eCorr) / S,
   m * r.Z + (m * r.H + (m % 2) * r.O) / 2,
   m * r.L + ((m + 1) / 2) * r.J⟩

private theorem evalGroupFromRec_eq (items : SBank StageItem) (j b s k a c x rem tx tz m : Nat)
    (F : Nat → Nat) (ht : k + a + c ≤ 10)
    (hitems : ∀ i, i ≤ k + a + c → k ≠ 0 → i ≠ 0 → k + a + c < 7 →
      items.get (itemIdx k a c i) = makeStageItem b s k a c i) :
    evalGroupFromRec (buildPrefixRec items j b s k a c x rem tx tz F) m =
      total3 (fun i => edge j b s k a c i m (fun h => F (tagKey i (k + a + c - i) x rem h tx tz)))
        (k + a + c + 1) := by
  let t := k + a + c
  let parts : Nat → Nat × Nat × Nat × Nat × Nat := fun i =>
    edgeParts (makeStageItem b s k a c i) j k a c i (fun h => F (tagKey i (t - i) x rem h tx tz))
  let di : Nat → Nat := fun i => (parts i).1
  let zi : Nat → Nat := fun i => (parts i).2.1
  let hi : Nat → Nat := fun i => (parts i).2.2.1
  let li : Nat → Nat := fun i => (parts i).2.2.2.1
  let ji : Nat → Nat := fun i => (parts i).2.2.2.2
  let vi : Nat → Nat := fun i => (S - di i % S) % S
  have hloop : ∀ n, n ≤ t + 1 →
      buildPrefixRec.loop items j b s k a c x rem tx tz F t n =
        ⟨true, summ di n, summ zi n, summ hi n, summ (fun i => hi i % 2) n,
         summ li n, summ ji n, summ (fun i => vi i * (S * S) ^ i) n⟩ := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [buildPrefixRec.loop, ih (by omega), summ]
      have hit : (if t ≥ 7 ∨ k = 0 ∨ n = 0 then ⟨true, scalar b s k a c n, 0, 0, 0, 0, 0⟩
          else items.get (itemIdx k a c n)) = makeStageItem b s k a c n := by
        by_cases hsc : t ≥ 7 ∨ k = 0 ∨ n = 0
        · simp [hsc, makeStageItem, t]
        · simp only [hsc, ↓reduceIte]
          exact hitems n (by omega) (fun hk => hsc (.inr (.inl hk)))
            (fun hn0 => hsc (.inr (.inr hn0))) (by omega)
      rw [hit]
      rfl
  unfold buildPrefixRec evalGroupFromRec
  dsimp only
  rw [hloop (t + 1) (Nat.le_refl _)]
  have hflat : (m * summ di (t + 1) +
      (((m % S) * summ (fun i => vi i * (S * S) ^ i) (t + 1)) &&& maskFlat11) % (S * S - 1)) / S =
      summ (fun i => ceil (di i * m) S) (t + 1) := by
    have hmulV : (m % S) * summ (fun i => vi i * (S * S) ^ i) (t + 1) =
        summ (fun i => ((m % S) * vi i) * (S * S) ^ i) (t + 1) := by
      rw [← summ_mul_left]
      exact summ_congr fun i _ => (Nat.mul_assoc _ _ _).symm
    have hlt_x : ∀ i < t + 1, (m % S) * vi i < S * S := by
      intro i _
      have h1 : m % S < S := Nat.mod_lt m S_pos
      have h2 : vi i < S := Nat.mod_lt _ S_pos
      exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
    rw [hmulV, maskFlat11, land_maskFlat (by omega) hlt_x, mod_SS_sub_one,
      Nat.mod_eq_of_lt (summ_e_lt_SS_sub_one (by omega) (fun i _ => Nat.mod_lt _ S_pos))]
    have hsum : ∀ n, (m * summ di n + summ (fun i => ((m % S) * vi i) % S) n) / S =
        summ (fun i => ceil (di i * m) S) n ∧
        S ∣ (m * summ di n + summ (fun i => ((m % S) * vi i) % S) n) := by
      intro n
      induction n with
      | zero => simp [summ]
      | succ n ih =>
        obtain ⟨ih_eq, ih_dvd⟩ := ih
        obtain ⟨step_eq, step_dvd⟩ := ceil_mul_S_eq m (di n)
        have hrew : m * summ di (n + 1) + summ (fun i => ((m % S) * vi i) % S) (n + 1) =
            (m * summ di n + summ (fun i => ((m % S) * vi i) % S) n) +
            (m * di n + ((m % S) * vi n) % S) := by
          simp only [summ, Nat.mul_add]; omega
        rw [hrew, summ, Nat.add_div_of_dvd_right step_dvd, ih_eq, step_eq]
        exact ⟨rfl, Nat.dvd_add ih_dvd step_dvd⟩
    exact (hsum (t + 1)).1
  have hzero : m * summ zi (t + 1) +
      (m * summ hi (t + 1) + (m % 2) * summ (fun i => hi i % 2) (t + 1)) / 2 =
      summ (fun i => m * zi i + ceil (m * hi i) 2) (t + 1) := by
    rw [← summ_mul_left, summ_add]
    congr 1
    have hsum : ∀ n, (m * summ hi n + (m % 2) * summ (fun i => hi i % 2) n) / 2 =
        summ (fun i => ceil (m * hi i) 2) n ∧
        2 ∣ (m * summ hi n + (m % 2) * summ (fun i => hi i % 2) n) := by
      intro n
      induction n with
      | zero => simp [summ]
      | succ n ih =>
        obtain ⟨ih_eq, ih_dvd⟩ := ih
        obtain ⟨step_eq, step_dvd⟩ := ceil_mul_two_eq m (hi n)
        have hrew : m * summ hi (n + 1) + (m % 2) * summ (fun i => hi i % 2) (n + 1) =
            (m * summ hi n + (m % 2) * summ (fun i => hi i % 2) n) +
            (m * hi n + (m % 2) * (hi n % 2)) := by
          simp only [summ, Nat.mul_add]; omega
        rw [hrew, summ, Nat.add_div_of_dvd_right step_dvd, ih_eq, step_eq]
        exact ⟨rfl, Nat.dvd_add ih_dvd step_dvd⟩
    exact (hsum (t + 1)).1
  have hmany : m * summ li (t + 1) + ((m + 1) / 2) * summ ji (t + 1) =
      summ (fun i => m * li i + ceil m 2 * ji i) (t + 1) := by
    rw [← summ_mul_left, ← summ_mul_left, ← summ_add]
    exact summ_congr fun i _ => rfl
  have htot : ∀ n, total3 (fun i => ⟨ceil (di i * m) S, m * zi i + ceil (m * hi i) 2,
      m * li i + ceil m 2 * ji i⟩) n =
      ⟨summ (fun i => ceil (di i * m) S) n,
       summ (fun i => m * zi i + ceil (m * hi i) 2) n,
       summ (fun i => m * li i + ceil m 2 * ji i) n⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [total3, plus, ih, summ]
  rw [hflat, hzero, hmany, ← htot (t + 1)]
  exact total3_congr fun i _ => (edge_eq_parts j b s k a c i m _).symm

/-! ## 6. Stage banks (`ptBank`, `rareBank`, `optStopBank`, `prefBanks`) & `certifyFast` -/

def ptIdx (k a c : Nat) : Nat := (k * 8 + a) * 8 + c

def buildPlainTailBank (b s q : Nat) (U : Nat → Nat) : SBank Nat :=
  buildStrict forceNat (fun idx =>
    let c := idx % 8
    let r1 := idx / 8
    let a := r1 % 8
    let k := r1 / 8
    if k > 10 ∨ a + c > 6 ∨ k + a + c > q ∨ blocked s a c then 0
    else plainTail b s k a c U) 10 0 1

private theorem buildPlainTailBank_get (b s q : Nat) (U : Nat → Nat) (k a c : Nat)
    (hk : k ≤ 10) (hac : a + c ≤ 6) (hkac : k + a + c ≤ q) (hbl : blocked s a c = false) :
    (buildPlainTailBank b s q U).get (ptIdx k a c) = plainTail b s k a c U := by
  unfold buildPlainTailBank ptIdx
  rw [buildStrict_get0 forceNat forceNat_eq _ 10 _ (by omega)]
  have h1 : ((k * 8 + a) * 8 + c) % 8 = c := by omega
  have h2 : ((k * 8 + a) * 8 + c) / 8 = k * 8 + a := by omega
  have h3 : (k * 8 + a) % 8 = a := by omega
  have h4 : (k * 8 + a) / 8 = k := by omega
  simp only [h1, h2, h3, h4, hbl]
  rw [if_neg (by omega)]

def fastRare (u q j k : Nat) (uBank : SBank Nat) : Nat :=
  let s := start u j
  let N := q - k
  if N < 7 then 0
  else
    summ (fun c => summ (fun a =>
      if a + c < 7 ∨ blocked s a c then 0 else
      ceil (trinom N a c * plainTail (shape j) s k a c uBank.get) (2048 ^ (a + c)))
        (if s ≥ 2 then 1 else N - c + 1)) (if s = 4 then 1 else N + 1)

private theorem fastRare_eq (u q j k : Nat) (U : Nat → Nat) (uBank : SBank Nat)
    (hq : q < 32) (hk : k ≤ q) (hU : ∀ i < 32, uBank.get i = U i) :
    fastRare u q j k uBank = rare u q j k (memo U) := by
  unfold fastRare rare
  by_cases hlt : q - k < 7
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    refine summ_congr fun c hc => summ_congr fun a ha => ?_
    by_cases hcond : a + c < 7 ∨ blocked (start u j) a c = true
    · simp [hcond]
    · simp only [hcond, ↓reduceIte]
      have hac : a + c ≤ q - k := by split at hc <;> split at ha <;> omega
      rw [trinom_eq (q - k) a c hac]
      congr 2
      exact plainTail_congr _ _ _ _ _ fun i hi => by rw [hU i (by omega), memo_eq]

def stopIdx (k sxy z tz : Nat) : Nat := ((k * 11 + sxy) * 11 + z) * 2 + tz

def buildStopBank (q : Nat) : SBank Nat :=
  buildStrict forceNat (fun idx =>
    let tz := idx % 2
    let r1 := idx / 2
    let z := r1 % 11
    let r2 := r1 / 11
    let sxy := r2 % 11
    let k := r2 / 11
    if k + sxy + z > 10 ∨ k + sxy + z > q ∨ tz > z then 0
    else terminal 16 q k (q - k - sxy - z) z tz) 12 0 1

private theorem buildStopBank_get (q k x y z tz : Nat)
    (h10 : k + (x + y) + z ≤ 10) (hq : k + (x + y) + z ≤ q) (htz : tz ≤ z) (htz1 : tz ≤ 1) :
    (buildStopBank q).get (stopIdx k (x + y) z tz) =
      terminal 16 q k (q - k - x - y - z) z tz := by
  unfold buildStopBank stopIdx
  rw [buildStrict_get0 forceNat forceNat_eq _ 12 _ (by omega)]
  have h1 : (((k * 11 + (x + y)) * 11 + z) * 2 + tz) % 2 = tz := by omega
  have h2 : (((k * 11 + (x + y)) * 11 + z) * 2 + tz) / 2 = (k * 11 + (x + y)) * 11 + z := by omega
  have h3 : ((k * 11 + (x + y)) * 11 + z) % 11 = z := by omega
  have h4 : ((k * 11 + (x + y)) * 11 + z) / 11 = k * 11 + (x + y) := by omega
  have h5 : (k * 11 + (x + y)) % 11 = x + y := by omega
  have h6 : (k * 11 + (x + y)) / 11 = k := by omega
  simp only [h1, h2, h3, h4, h5, h6]
  rw [if_neg (by omega)]
  congr 1; omega

def lookupStop (q : Nat) (sBank : SBank Nat) (v : Nat) : Nat :=
  unfoldKey (fun k x y z _ _ tz =>
    if k + (x + y) + z ≤ 10 ∧ k + (x + y) + z ≤ q ∧ tz ≤ z ∧ tz ≤ 1 then
      sBank.get (stopIdx k (x + y) z tz)
    else
      terminal 16 q k (q - k - x - y - z) z tz) v

private theorem lookupStop_eq (q : Nat) (v : Nat) :
    lookupStop q (buildStopBank q) v = stopAt q v := by
  unfold lookupStop stopAt unfoldKey
  simp only [canon_eq]
  by_cases h : v % 32 + (v / 32 % 32 + v / 1024 % 32) + v / 32768 % 32 ≤ 10 ∧
      v % 32 + (v / 32 % 32 + v / 1024 % 32) + v / 32768 % 32 ≤ q ∧
      v / 4194304 % 2 ≤ v / 32768 % 32 ∧ v / 4194304 % 2 ≤ 1
  · rw [if_pos h]
    exact buildStopBank_get q _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
  · rw [if_neg h]

def withOptStopBank {β : Type} (d q : Nat) (F : Nat → Nat) (k : (Nat → Nat) → β) : β :=
  if d = 0 then
    withStrict forceNat (buildStopBank q) fun sBank => k (lookupStop q sBank)
  else k (memo F)

private theorem withOptStopBank_eq {β : Type} (u d q : Nat) (F : Nat → Nat)
    (hF : F = phase (firstWidth u (11 - d)) q d) (k : (Nat → Nat) → β) :
    withOptStopBank d q F k = k (memo F) := by
  unfold withOptStopBank
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl, withStrict_eq forceNat forceNat_eq]
    congr 1
    funext v
    rw [lookupStop_eq, memo_eq, hF]
    rfl
  · rw [if_neg hd]

def prefInnerDepth (j : Nat) : Nat :=
  if j ≤ 8 then 7 else if j = 9 then 8 else 9

def prefInnerIdx (j x rem tx tz : Nat) : Nat :=
  if j ≤ 8 then x * 11 + rem
  else if j = 9 then (x * 11 + rem) * 2 + tx
  else ((x * 11 + rem) * 2 + tx) * 2 + tz

def buildPrefInner (items : SBank StageItem) (j b s k a c : Nat) (F : Nat → Nat) : SBank PrefixRec :=
  let t := k + a + c
  buildStrict forcePrefix (fun idx =>
    let (x, rem, tx, tz) :=
      if j ≤ 8 then (idx / 11, idx % 11, 0, 0)
      else if j = 9 then
        let q1 := idx / 2
        (q1 / 11, q1 % 11, idx % 2, 0)
      else
        let q1 := idx / 2
        let q2 := q1 / 2
        (q2 / 11, q2 % 11, q1 % 2, idx % 2)
    if t + x + rem ≥ 11 ∨ tx > x ∨ tz > rem then default
    else buildPrefixRec items j b s k a c x rem tx tz F) (prefInnerDepth j) 0 1

private theorem buildPrefInner_get (items : SBank StageItem) (j b s k a c x rem tx tz : Nat)
    (F : Nat → Nat) (htxr : k + a + c + x + rem < 11) (htx : tx ≤ x) (htz : tz ≤ rem)
    (htxB : tx ≤ if j = 9 ∨ j ≥ 10 then 1 else 0)
    (htzB : tz ≤ if j ≥ 10 then 1 else 0) :
    (buildPrefInner items j b s k a c F).get (prefInnerIdx j x rem tx tz) =
      buildPrefixRec items j b s k a c x rem tx tz F := by
  unfold buildPrefInner prefInnerIdx prefInnerDepth
  by_cases hj8 : j ≤ 8
  · simp only [hj8, ↓reduceIte]
    have htx0 : tx = 0 := by
      have : ¬ (j = 9 ∨ j ≥ 10) := by omega
      simp [this] at htxB; omega
    have htz0 : tz = 0 := by
      have : ¬ (j ≥ 10) := by omega
      simp [this] at htzB; omega
    subst htx0; subst htz0
    rw [buildStrict_get0 forcePrefix forcePrefix_eq _ 7 _ (by omega)]
    have h1 : (x * 11 + rem) / 11 = x := by omega
    have h2 : (x * 11 + rem) % 11 = rem := by omega
    simp only [hj8, ↓reduceIte, h1, h2]
    rw [if_neg (by omega)]
  · by_cases hj9 : j = 9
    · simp only [hj8, hj9, ↓reduceIte]
      have htz0 : tz = 0 := by
        have : ¬ (j ≥ 10) := by omega
        simp [this] at htzB; omega
      have htx1 : tx ≤ 1 := by simp [hj9] at htxB; exact htxB
      subst htz0
      rw [buildStrict_get0 forcePrefix forcePrefix_eq _ 8 _ (by omega)]
      have h1 : ((x * 11 + rem) * 2 + tx) / 2 = x * 11 + rem := by omega
      have h2 : ((x * 11 + rem) * 2 + tx) % 2 = tx := by omega
      have h3 : (x * 11 + rem) / 11 = x := by omega
      have h4 : (x * 11 + rem) % 11 = rem := by omega
      simp only [hj8, hj9, ↓reduceIte, h1, h2, h3, h4]
      rw [if_neg (by omega)]
    · have hj10 : j ≥ 10 := by omega
      have htx1 : tx ≤ 1 := by simp [hj10] at htxB; exact htxB
      have htz1 : tz ≤ 1 := by simp [hj10] at htzB; exact htzB
      simp only [hj8, hj9, ↓reduceIte]
      rw [buildStrict_get0 forcePrefix forcePrefix_eq _ 9 _ (by omega)]
      have h1 : (((x * 11 + rem) * 2 + tx) * 2 + tz) / 2 = (x * 11 + rem) * 2 + tx := by omega
      have h2 : (((x * 11 + rem) * 2 + tx) * 2 + tz) % 2 = tz := by omega
      have h3 : ((x * 11 + rem) * 2 + tx) / 2 = x * 11 + rem := by omega
      have h4 : ((x * 11 + rem) * 2 + tx) % 2 = tx := by omega
      have h5 : (x * 11 + rem) / 11 = x := by omega
      have h6 : (x * 11 + rem) % 11 = rem := by omega
      simp only [hj8, hj9, ↓reduceIte, h1, h2, h3, h4, h5, h6]
      rw [if_neg (by omega)]

def buildPrefBanks (items : SBank StageItem) (j b s : Nat) (F : Nat → Nat) :
    SBank (SBank PrefixRec) :=
  buildStrict forcePrefixBank (fun idx =>
    let c := idx % 8
    let r1 := idx / 8
    let a := r1 % 8
    let k := r1 / 8
    if k + a + c > 10 ∨ a + c > 6 ∨ blocked s a c then .leaf default
    else buildPrefInner items j b s k a c F) 10 0 1

private theorem buildPrefBanks_get (items : SBank StageItem) (j b s k a c : Nat) (F : Nat → Nat)
    (ht : k + a + c ≤ 10) (hac : a + c ≤ 6) (hbl : blocked s a c = false) :
    (buildPrefBanks items j b s F).get (ptIdx k a c) = buildPrefInner items j b s k a c F := by
  unfold buildPrefBanks ptIdx
  rw [buildStrict_get0 forcePrefixBank forcePrefixBank_eq _ 10 _ (by omega)]
  have h1 : ((k * 8 + a) * 8 + c) % 8 = c := by omega
  have h2 : ((k * 8 + a) * 8 + c) / 8 = k * 8 + a := by omega
  have h3 : (k * 8 + a) % 8 = a := by omega
  have h4 : (k * 8 + a) / 8 = k := by omega
  simp only [h1, h2, h3, h4, hbl]
  rw [if_neg (by omega)]

def fastStepWithBanks (u q j : Nat) (U F : Nat → Nat)
    (ptBank rareBank : SBank Nat) (prefBanks : SBank (SBank PrefixRec))
    (k x y z tx ty tz : Nat) : Nat :=
  let D := den u j
  let s := start u j
  let b := shape j
  let n := q - k - x - y - z
  let busy := (if k ≤ 10 then rareBank.get k else rare u q j k U) * 2 ^ (3 * tx + 2 * ty + tz)
  let t := total3 (fun c => total3 (fun a =>
    let p := fastPolyCoef n y z ty tz (num u j) D a c
    if p = 0 ∨ blocked s a c then ⟨0, 0, 0⟩ else
    let t0 := k + a + c
    let rem := min y (q - t0 - x)
    let tzIn := min ty rem
    let dPow := D ^ (a + c)
    if t0 + x + rem ≥ 11 then
      let pt := if k ≤ 10 ∧ a + c ≤ 6 ∧ t0 ≤ q then ptBank.get (ptIdx k a c)
                else plainTail b s k a c U
      ⟨ceil (p * pt) dPow * 2 ^ (2 * tx + tzIn), 0, 0⟩
    else if a + c ≤ 6 ∧ tx ≤ x ∧ tzIn ≤ rem ∧
        tx ≤ (if j = 9 ∨ j ≥ 10 then 1 else 0) ∧ tzIn ≤ (if j ≥ 10 then 1 else 0) then
      let m := ceil (p * S) (dPow * divisor b k a c)
      evalGroupFromRec ((prefBanks.get (ptIdx k a c)).get (prefInnerIdx j x rem tx tzIn)) m
    else
      groupDebt j b s k a c x y tx ty q p D U F)
      (if s ≥ 2 then 1 else min (6 - c) (min (n + z) (q - k - x - c)) + 1))
      (if s = 4 then 1 else min 6 (q - k - x) + 1)
  finish ⟨busy + t.flat, t.zero, t.many⟩

private theorem fastStepWithBanks_eq (u q j : Nat) (U F : Nat → Nat) (hq : q < 32)
    (k x y z tx ty tz : Nat) :
    let uBank := buildStrict forceNat U 5 0 1
    let items := buildStageItems (shape j) (start u j)
    let ptBank := buildPlainTailBank (shape j) (start u j) q uBank.get
    let rareBank := buildStrict forceNat (fun kk => if kk ≤ q then fastRare u q j kk uBank else rare u q j kk (memo U)) 4 0 1
    let prefBanks := buildPrefBanks items j (shape j) (start u j) (memo F)
    fastStepWithBanks u q j (memo U) (memo F) ptBank rareBank prefBanks k x y z tx ty tz =
      fastStep u q j k x y z tx ty tz (memo U) (memo F) := by
  dsimp only
  unfold fastStepWithBanks fastStep
  have huBank : ∀ i < 32, (buildStrict forceNat U 5 0 1).get i = U i :=
    fun i hi => buildStrict_get0 forceNat forceNat_eq U 5 i hi
  have hbusy : (if k ≤ 10 then (buildStrict forceNat
      (fun kk => if kk ≤ q then fastRare u q j kk (buildStrict forceNat U 5 0 1)
                 else rare u q j kk (memo U)) 4 0 1).get k
      else rare u q j k (memo U)) = rare u q j k (memo U) := by
    by_cases hk10 : k ≤ 10
    · rw [if_pos hk10, buildStrict_get0 forceNat forceNat_eq _ 4 k (by omega)]
      by_cases hkq : k ≤ q
      · rw [if_pos hkq]; exact fastRare_eq u q j k U _ hq hkq huBank
      · rw [if_neg hkq]
    · rw [if_neg hk10]
  rw [hbusy]
  congr 1
  congr 1
  refine total3_congr fun c hc => total3_congr fun a ha => ?_
  rw [fastPolyCoef_eq]
  by_cases hskip : coef (poly (q - k - x - y - z) y z ty tz (num u j) (den u j)) a c = 0 ∨
      blocked (start u j) a c = true
  · simp [hskip]
  · simp only [hskip, ↓reduceIte]
    have hbl : blocked (start u j) a c = false := by
      cases hb : blocked (start u j) a c
      · rfl
      · exact (hskip (.inr hb)).elim
    unfold groupDebt
    by_cases htail : k + a + c + x + min y (q - (k + a + c) - x) ≥ 11
    · rw [if_pos htail, if_pos htail]
      by_cases hpt : k ≤ 10 ∧ a + c ≤ 6 ∧ k + a + c ≤ q
      · rw [if_pos hpt, buildPlainTailBank_get _ _ _ _ _ _ _ hpt.1 hpt.2.1 hpt.2.2 hbl]
        congr 3
        exact plainTail_congr _ _ _ _ _ fun i hi => by rw [huBank i (by omega), memo_eq]
      · rw [if_neg hpt]
    · rw [if_neg htail, if_neg htail]
      by_cases hpref : a + c ≤ 6 ∧ tx ≤ x ∧ min ty (min y (q - (k + a + c) - x)) ≤
          min y (q - (k + a + c) - x) ∧
          tx ≤ (if j = 9 ∨ j ≥ 10 then 1 else 0) ∧
          min ty (min y (q - (k + a + c) - x)) ≤ (if j ≥ 10 then 1 else 0)
      · rw [if_pos hpref]
        rw [buildPrefBanks_get _ _ _ _ _ _ _ _ (by omega) hpref.1 hbl]
        rw [buildPrefInner_get _ _ _ _ _ _ _ _ _ _ _ (by omega) hpref.2.1 hpref.2.2.1
          hpref.2.2.2.1 hpref.2.2.2.2]
        exact evalGroupFromRec_eq _ j (shape j) (start u j) k a c x
          (min y (q - (k + a + c) - x)) tx (min ty (min y (q - (k + a + c) - x))) _ (memo F)
          (by omega) fun i hi hk0 hi0 ht7 => buildStageItems_get _ _ k a c i hk0 hi0 ht7 hi hbl
      · rw [if_neg hpref]
        rfl

def fastAtWithBanks (u q j : Nat) (U F : Nat → Nat)
    (ptBank rareBank : SBank Nat) (prefBanks : SBank (SBank PrefixRec)) : Nat → Nat :=
  unfoldKey fun k x y z tx ty tz =>
    canon k fun k => canon x fun x => canon y fun y => canon z fun z =>
    canon tx fun tx => canon ty fun ty => canon tz fun tz =>
      fastStepWithBanks u q j U F ptBank rareBank prefBanks k x y z tx ty tz

def checkStageFast (u q d : Nat) (U F : Nat → Nat) (tTree : Tree) : Bool :=
  let uSt := firstWidth u (10 - d)
  let j := 10 - d
  if q > 28 then Tree.test (uncached u q d U F) tTree
  else
    withStrict forceNat (buildStrict forceNat U 5 0 1) fun uBank =>
    withStrict forceItem (buildStageItems (shape j) (start uSt j)) fun itemBank =>
    withStrict forceNat (buildPlainTailBank (shape j) (start uSt j) q uBank.get) fun ptBank =>
    withStrict forceNat (buildStrict forceNat
      (fun kk => if kk ≤ q then fastRare uSt q j kk uBank else rare uSt q j kk (memo U)) 4 0 1) fun rareBank =>
    withOptStopBank d q F fun F' =>
    withStrict forcePrefixBank (buildPrefBanks itemBank j (shape j) (start uSt j) F') fun prefBanks =>
      Tree.test (fastAtWithBanks uSt q j (memo U) F' ptBank rareBank prefBanks) tTree

theorem certifyFast (u q d : Nat) (U F : Nat → Nat) (tTree : Tree)
    (hU : U = uniform (firstWidth u (11 - d)) q d)
    (hF : F = phase (firstWidth u (11 - d)) q d)
    (ht : checkStageFast u q d U F tTree = true) :
    Tree.read (uncached u q d U F) tTree = phase u q (d + 1) := by
  have htest : Tree.test (uncached u q d U F) tTree = true := by
    unfold checkStageFast at ht
    by_cases hq : q > 28
    · rw [if_pos hq] at ht; exact ht
    · rw [if_neg hq,
        withStrict_eq forceNat forceNat_eq,
        withStrict_eq forceItem forceItem_eq,
        withStrict_eq forceNat forceNat_eq,
        withStrict_eq forceNat forceNat_eq,
        withOptStopBank_eq u d q F hF,
        withStrict_eq forcePrefixBank forcePrefixBank_eq] at ht
      rw [← ht]
      refine tree_test_congr tTree fun v => ?_
      unfold uncached fastAt fastAtWithBanks unfoldKey
      simp only [canon_eq]
      exact (fastStepWithBanks_eq (firstWidth u (10 - d)) q (10 - d) U F (by omega)
        _ _ _ _ _ _ _).symm
  exact cached _ _ tTree htest (phaseNext u q d U F hU hF)

/-! ## 7. Two-stage finalizer (`finishTwoStagesFast` and `finishTwoStagesFast_eq`) -/

def buildF10Bank (u q : Nat) (U9 F9 : Nat → Nat)
    (ptBank1 rareBank1 : SBank Nat) (prefBanks1 : SBank (SBank PrefixRec)) : SBank Nat :=
  buildStrict forceNat (fun idx =>
    let x := idx % 11
    let i := idx / 11
    if i + x > 10 then 0
    else fastStepWithBanks u q 1 U9 F9 ptBank1 rareBank1 prefBanks1 i x 0 0 0 0 0) 7 0 1

private theorem buildF10Bank_get (u q : Nat) (U9 F9 : Nat → Nat)
    (ptBank1 rareBank1 : SBank Nat) (prefBanks1 : SBank (SBank PrefixRec))
    (i x : Nat) (hix : i + x ≤ 10) :
    (buildF10Bank u q U9 F9 ptBank1 rareBank1 prefBanks1).get (i * 11 + x) =
      fastStepWithBanks u q 1 U9 F9 ptBank1 rareBank1 prefBanks1 i x 0 0 0 0 0 := by
  unfold buildF10Bank
  rw [buildStrict_get0 forceNat forceNat_eq _ 7 _ (by omega)]
  have h1 : (i * 11 + x) % 11 = x := by omega
  have h2 : (i * 11 + x) / 11 = i := by omega
  simp only [h1, h2]
  rw [if_neg (by omega)]

def lookupF10 (f10Bank : SBank Nat) (f10Fallback : Nat → Nat) (v : Nat) : Nat :=
  unfoldKey (fun i x y z tx ty tz =>
    if i + x ≤ 10 ∧ y = 0 ∧ z = 0 ∧ tx = 0 ∧ ty = 0 ∧ tz = 0 then
      f10Bank.get (i * 11 + x)
    else f10Fallback v) v

def finishTwoStagesFast (u q r : Nat) (U9 F9 : Nat → Nat) : Nat :=
  if q > 28 then
    let f10 := uncached u q 9 U9 F9
    let g10 := fun k => broad u q 1 k (memo U9)
    runWith u q r (fun k => broad u q 0 k (memo g10)) (uncached u q 10 g10 f10)
  else
    withStrict forceNat (buildStrict forceNat U9 5 0 1) fun u9Bank =>
    withStrict forceNat (buildStrict forceNat
      (fun k => if k ≤ q then broadAtFast u q 1 k u9Bank else broad u q 1 k (memo U9)) 5 0 1) fun g10Bank =>
    withStrict forceItem (buildStageItems (shape 1) (start u 1)) fun itemBank1 =>
    withStrict forceNat (buildPlainTailBank (shape 1) (start u 1) q u9Bank.get) fun ptBank1 =>
    withStrict forceNat (buildStrict forceNat
      (fun kk => if kk ≤ q then fastRare u q 1 kk u9Bank else rare u q 1 kk (memo U9)) 4 0 1) fun rareBank1 =>
    withStrict forcePrefixBank (buildPrefBanks itemBank1 1 (shape 1) (start u 1) (memo F9)) fun prefBanks1 =>
    withStrict forceNat (buildF10Bank u q (memo U9) (memo F9) ptBank1 rareBank1 prefBanks1) fun f10Bank =>
    let f10Fn := lookupF10 f10Bank (uncached u q 9 U9 F9)
    withStrict forceItem (buildStageItems (shape 0) (start u 0)) fun itemBank0 =>
    withStrict forceNat (buildPlainTailBank (shape 0) (start u 0) q g10Bank.get) fun ptBank0 =>
    withStrict forceNat (buildStrict forceNat
      (fun kk => if kk ≤ q then fastRare u q 0 kk g10Bank else rare u q 0 kk g10Bank.get) 4 0 1) fun rareBank0 =>
    withStrict forcePrefixBank (buildPrefBanks itemBank0 0 (shape 0) (start u 0) f10Fn) fun prefBanks0 =>
      summ (fun k =>
        let val :=
          if k ≥ 11 then merge (broadAtFast u q 0 k g10Bank)
          else fastStepWithBanks u q 0 g10Bank.get f10Fn ptBank0 rareBank0 prefBanks0 k 0 0 0 0 0
        choose q k * (u - 1) ^ (q - k) * ((val >>> (W * r)) % B)) (q + 1)

private theorem uniform_eq_16 (u q d : Nat) (hd : d ≤ 9) :
    uniform u q d = uniform 16 q d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext k
    simp only [uniform, ih (by omega)]
    have hs : start u (10 - d) = start 16 (10 - d) := by
      unfold start
      have h1 : 10 - d ≠ 0 := by omega
      have h2 : 10 - d ≠ 1 := by omega
      simp [h1, h2]
    unfold broad
    rw [hs]

private theorem phase_eq_16 (u q d : Nat) (hd : d ≤ 9) :
    phase u q d = phase 16 q d := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [phase]
    have h1 : firstWidth u (10 - d) = 16 := by unfold firstWidth; simp [show ¬ (10 - d ≤ 1) by omega]
    have h2 : firstWidth u (11 - d) = 16 := by unfold firstWidth; simp [show ¬ (11 - d ≤ 1) by omega]
    have h3 : firstWidth 16 (10 - d) = 16 := by unfold firstWidth; simp [show ¬ (10 - d ≤ 1) by omega]
    have h4 : firstWidth 16 (11 - d) = 16 := by unfold firstWidth; simp [show ¬ (11 - d ≤ 1) by omega]
    rw [h1, h2, h3, h4]

theorem finishTwoStagesFast_eq (u q r : Nat) (U9 F9 : Nat → Nat)
    (hU : U9 = uniform u q 9) (hF : F9 = phase u q 9) :
    finishTwoStagesFast u q r U9 F9 = finishAt u q r := by
  let g10 := fun k => broad u q 1 k (memo U9)
  let f10 := uncached u q 9 U9 F9
  let g11 := fun k => broad u q 0 k (memo g10)
  let f11 := uncached u q 10 g10 f10
  have hG10 : g10 = uniform u q 10 := by
    funext k; unfold g10; rw [hU]; rfl
  have hF10 : f10 = phase u q 10 := by
    have hU' : U9 = uniform (firstWidth u (11 - 9)) q 9 :=
      hU.trans (uniform_eq_16 u q 9 (by omega))
    have hF' : F9 = phase (firstWidth u (11 - 9)) q 9 :=
      hF.trans (phase_eq_16 u q 9 (by omega))
    exact phaseNext u q 9 U9 F9 hU' hF'
  have hG11 : g11 = uniform u q 11 := by
    funext k; unfold g11; rw [hG10]; rfl
  have hF11 : f11 = phase u q 11 :=
    phaseNext u q 10 g10 f10 hG10 hF10
  rw [finishWith u q r g11 f11 hG11 hF11]
  unfold finishTwoStagesFast
  by_cases hq : q > 28
  · rw [if_pos hq]
  · rw [if_neg hq,
      withStrict_eq forceNat forceNat_eq,
      withStrict_eq forceNat forceNat_eq,
      withStrict_eq forceItem forceItem_eq,
      withStrict_eq forceNat forceNat_eq,
      withStrict_eq forceNat forceNat_eq,
      withStrict_eq forcePrefixBank forcePrefixBank_eq,
      withStrict_eq forceNat forceNat_eq,
      withStrict_eq forceItem forceItem_eq,
      withStrict_eq forceNat forceNat_eq,
      withStrict_eq forceNat forceNat_eq,
      withStrict_eq forcePrefixBank forcePrefixBank_eq]
    have hu9 : ∀ i < 32, (buildStrict forceNat U9 5 0 1).get i = U9 i :=
      fun i hi => buildStrict_get0 forceNat forceNat_eq U9 5 i hi
    have hg10Bank : ∀ i < 32, (buildStrict forceNat
        (fun k => if k ≤ q then broadAtFast u q 1 k (buildStrict forceNat U9 5 0 1)
                  else broad u q 1 k (memo U9)) 5 0 1).get i = g10 i := by
      intro i hi
      rw [buildStrict_get0 forceNat forceNat_eq _ 5 i hi]
      by_cases hik : i ≤ q
      · rw [if_pos hik]; exact broadAtFast_eq u q 1 i U9 _ (by omega) hik hu9
      · rw [if_neg hik]
    have hf10Eq : lookupF10 (buildF10Bank u q (memo U9) (memo F9)
        (buildPlainTailBank (shape 1) (start u 1) q (buildStrict forceNat U9 5 0 1).get)
        (buildStrict forceNat (fun kk => if kk ≤ q then fastRare u q 1 kk (buildStrict forceNat U9 5 0 1)
          else rare u q 1 kk (memo U9)) 4 0 1)
        (buildPrefBanks (buildStageItems (shape 1) (start u 1)) 1 (shape 1) (start u 1) (memo F9)))
        f10 = memo f10 := by
      funext v
      rw [memo_eq]
      unfold lookupF10 unfoldKey
      by_cases hv : v % 32 + v / 32 % 32 ≤ 10 ∧ v / 1024 % 32 = 0 ∧ v / 32768 % 32 = 0 ∧
          v / 1048576 % 2 = 0 ∧ v / 2097152 % 2 = 0 ∧ v / 4194304 % 2 = 0
      · rw [if_pos hv, buildF10Bank_get u q _ _ _ _ _ _ _ hv.1]
        have hfw1 : firstWidth u (10 - 9) = u := by simp [firstWidth]
        have hf10v : f10 v = fastStep u q 1 (v % 32) (v / 32 % 32) 0 0 0 0 0 (memo U9) (memo F9) := by
          unfold f10 uncached fastAt unfoldKey
          simp only [hfw1, canon_eq, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]
        rw [hf10v]
        exact fastStepWithBanks_eq u q 1 U9 F9 (by omega) (v % 32) (v / 32 % 32) 0 0 0 0 0
      · rw [if_neg hv]
    unfold runWith
    refine summ_congr fun k hk => ?_
    congr 2
    by_cases hk11 : k ≥ 11
    · rw [if_pos hk11, if_pos hk11]
      congr 1
      exact broadAtFast_eq u q 0 k g10 _ (by omega) (by omega) hg10Bank
    · rw [if_neg hk11, if_neg hk11, memo_eq]
      have hf11k : f11 k = fastStep u q 0 k 0 0 0 0 0 0 (memo g10) (memo f10) := by
        unfold f11 uncached fastAt unfoldKey
        have hfw0 : firstWidth u (10 - 10) = u := by simp [firstWidth]
        have hk32 : k % 32 = k := Nat.mod_eq_of_lt (by omega)
        have hd1 : k / 32 = 0 := Nat.div_eq_of_lt (by omega)
        have hd2 : k / 1024 = 0 := Nat.div_eq_of_lt (by omega)
        have hd3 : k / 32768 = 0 := Nat.div_eq_of_lt (by omega)
        have hd4 : k / 1048576 = 0 := Nat.div_eq_of_lt (by omega)
        have hd5 : k / 2097152 = 0 := Nat.div_eq_of_lt (by omega)
        have hd6 : k / 4194304 = 0 := Nat.div_eq_of_lt (by omega)
        simp only [hfw0, canon_eq, hk32, hd1, hd2, hd3, hd4, hd5, hd6, Nat.zero_mod]
      rw [hf11k, hf10Eq]
      -- Connect g10Bank.get to (buildStrict forceNat g10 5 0 1).get via hg10Bank
      have hbank_eq : (buildStrict forceNat
          (fun k => if k ≤ q then broadAtFast u q 1 k (buildStrict forceNat U9 5 0 1)
                    else broad u q 1 k (memo U9)) 5 0 1) =
          buildStrict forceNat g10 5 0 1 := by
        have aux : ∀ d base stride, (∀ idx < 2 ^ d, base + stride * idx < 32) →
            buildStrict forceNat (fun k => if k ≤ q then broadAtFast u q 1 k (buildStrict forceNat U9 5 0 1)
              else broad u q 1 k (memo U9)) d base stride =
            buildStrict forceNat g10 d base stride := by
          intro d
          induction d with
          | zero =>
            intro base stride hlt
            simp only [buildStrict, strictLeaf_eq forceNat forceNat_eq]
            congr 1
            have hb : base < 32 := by simpa using hlt 0 (by decide)
            by_cases hbq : base ≤ q
            · rw [if_pos hbq]; exact broadAtFast_eq u q 1 base U9 _ (by omega) hbq hu9
            · rw [if_neg hbq]
          | succ d ih =>
            intro base stride hlt
            simp only [buildStrict, strictBit_eq forceNat forceNat_eq]
            have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
            congr 1
            · exact ih base (2 * stride) fun idx hidx => by
                have := hlt (2 * idx) (by omega)
                rw [Nat.mul_assoc]
                exact this
            · exact ih (base + stride) (2 * stride) fun idx hidx => by
                have := hlt (2 * idx + 1) (by omega)
                have : base + stride + 2 * stride * idx = base + stride * (2 * idx + 1) := by
                  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 stride, Nat.mul_assoc]; omega
                rw [this]
                exact this
        exact aux 5 0 1 fun idx hidx => by simpa using hidx
      rw [hbank_eq]
      have hrare0 : (buildStrict forceNat (fun kk => if kk ≤ q then
            fastRare u q 0 kk (buildStrict forceNat g10 5 0 1)
            else rare u q 0 kk (buildStrict forceNat g10 5 0 1).get) 4 0 1) =
          buildStrict forceNat (fun kk => if kk ≤ q then
            fastRare u q 0 kk (buildStrict forceNat g10 5 0 1)
            else rare u q 0 kk (memo g10)) 4 0 1 := by
        have aux : ∀ d base stride, (∀ idx < 2 ^ d, base + stride * idx < 16) →
            buildStrict forceNat (fun kk => if kk ≤ q then
              fastRare u q 0 kk (buildStrict forceNat g10 5 0 1)
              else rare u q 0 kk (buildStrict forceNat g10 5 0 1).get) d base stride =
            buildStrict forceNat (fun kk => if kk ≤ q then
              fastRare u q 0 kk (buildStrict forceNat g10 5 0 1)
              else rare u q 0 kk (memo g10)) d base stride := by
          intro d
          induction d with
          | zero =>
            intro base stride hlt
            simp only [buildStrict, strictLeaf_eq forceNat forceNat_eq]
            congr 1
            by_cases hbq : base ≤ q
            · rw [if_pos hbq, if_pos hbq]
            · rw [if_neg hbq, if_neg hbq]
              have hlt7 : q - base < 7 := by omega
              simp [rare, hlt7]
          | succ d ih =>
            intro base stride hlt
            simp only [buildStrict, strictBit_eq forceNat forceNat_eq]
            have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
            congr 1
            · exact ih base (2 * stride) fun idx hidx => by
                have := hlt (2 * idx) (by omega); rw [Nat.mul_assoc]; exact this
            · exact ih (base + stride) (2 * stride) fun idx hidx => by
                have := hlt (2 * idx + 1) (by omega)
                have : base + stride + 2 * stride * idx = base + stride * (2 * idx + 1) := by
                  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 stride, Nat.mul_assoc]; omega
                rw [this]; exact this
        exact aux 4 0 1 fun idx hidx => by simpa using hidx
      rw [hrare0]
      have hfast0 := fastStepWithBanks_eq u q 0 g10 f10 (by omega) k 0 0 0 0 0
      -- In fastStepWithBanks, U is only used when k > 10 or t0 > q, neither holds here!
      have hU_unused : fastStepWithBanks u q 0 (buildStrict forceNat g10 5 0 1).get (memo f10)
          (buildPlainTailBank (shape 0) (start u 0) q (buildStrict forceNat g10 5 0 1).get)
          (buildStrict forceNat (fun kk => if kk ≤ q then
            fastRare u q 0 kk (buildStrict forceNat g10 5 0 1)
            else rare u q 0 kk (memo g10)) 4 0 1)
          (buildPrefBanks (buildStageItems (shape 0) (start u 0)) 0 (shape 0) (start u 0) (memo f10))
          k 0 0 0 0 0 =
        fastStepWithBanks u q 0 (memo g10) (memo f10)
          (buildPlainTailBank (shape 0) (start u 0) q (buildStrict forceNat g10 5 0 1).get)
          (buildStrict forceNat (fun kk => if kk ≤ q then
            fastRare u q 0 kk (buildStrict forceNat g10 5 0 1)
            else rare u q 0 kk (memo g10)) 4 0 1)
          (buildPrefBanks (buildStageItems (shape 0) (start u 0)) 0 (shape 0) (start u 0) (memo f10))
          k 0 0 0 0 0 := by
        unfold fastStepWithBanks
        simp only [show k ≤ 10 by omega, ↓reduceIte]
        congr 1; congr 1
        refine total3_congr fun c hc => total3_congr fun a ha => ?_
        have hs4 : start u 0 = 4 := rfl
        have hc0 : c = 0 := by simp [hs4] at hc; omega
        have ha0 : a = 0 := by simp [hs4] at ha; omega
        subst hc0; subst ha0
        by_cases hskip : fastPolyCoef (q - k - 0 - 0 - 0) 0 0 0 0 (num u 0) (den u 0) 0 0 = 0 ∨
            blocked (start u 0) 0 0 = true
        · simp [hskip]
        · simp only [hskip, ↓reduceIte]
          have htail : ¬ (k + 0 + 0 + 0 + min 0 (q - (k + 0 + 0) - 0) ≥ 11) := by omega
          have hpref : 0 + 0 ≤ 6 ∧ 0 ≤ 0 ∧
              min 0 (min 0 (q - (k + 0 + 0) - 0)) ≤ min 0 (q - (k + 0 + 0) - 0) ∧
              0 ≤ (if 0 = 9 ∨ 0 ≥ 10 then 1 else 0) ∧
              min 0 (min 0 (q - (k + 0 + 0) - 0)) ≤ (if 0 ≥ 10 then 1 else 0) := by omega
          simp only [htail, ↓reduceIte, hpref]
      rw [hU_unused]
      exact hfast0

def mkV (u q d : Nat) (U : Nat → Nat) (data : List Tree) (idx : Nat) : Nat → Nat :=
  Tree.read (fun k => broad u q (10 - d) k (memo U)) (fetch data idx)

def mkC (u q d : Nat) (U F : Nat → Nat) (data : List Tree) (idx : Nat) : Nat → Nat :=
  Tree.read (uncached u q d U F) (fetch data idx)

theorem cv (u q d : Nat) (U : Nat → Nat) (data : List Tree) (idx : Nat)
    (hU : U = uniform u q d)
    (ht : checkBroadFast u q (10 - d) U (fetch data idx) = true := by decide +kernel) :
    mkV u q d U data idx = uniform u q (d + 1) :=
  certifyBroadFast u q d U (fetch data idx) hU ht

theorem cc (u q d : Nat) (U F : Nat → Nat) (data : List Tree) (idx : Nat)
    (hU : U = uniform (firstWidth u (11 - d)) q d)
    (hF : F = phase (firstWidth u (11 - d)) q d)
    (ht : checkStageFast u q d U F (fetch data idx) = true := by decide +kernel) :
    mkC u q d U F data idx = phase u q (d + 1) :=
  certifyFast u q d U F (fetch data idx) hU hF ht

theorem finish2 (u q : Nat) (U9 F9 : Nat → Nat) {a b : Nat}
    (hU : U9 = uniform u q 9) (hF : F9 = phase u q 9)
    (h : finishTwoStagesFast u q 0 U9 F9 = a ∧ finishTwoStagesFast u q 16 U9 F9 = b := by decide +kernel) :
    finishAt u q 0 = a ∧ finishAt u q 16 = b := by
  rw [← finishTwoStagesFast_eq u q 0 U9 F9 hU hF, ← finishTwoStagesFast_eq u q 16 U9 F9 hU hF]
  exact h

end CheckFast
end Alias29.Integer
