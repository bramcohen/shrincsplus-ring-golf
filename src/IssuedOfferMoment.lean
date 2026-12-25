import OfferSlots
import Uniform2752SearchScan

/-! Price a capped offer scan on successful draws, with a nonnegative
weight for the accepted answer. The weight may depend on the remaining
offers and rejection slots. Only its mean on passing answers needs to
be monotone in those two counters. -/

namespace Uniform2752.Offers.Issued
open Alias29.SignRetry Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {X : Type} [DecidableEq X] (matched ok : Finset X)
    (w : Nat → Nat → X → ℝ)

/-- Pay the weight at the first successful offer, using counters just
before that offer. Exhausting either limit gives weight zero. -/
def reward : (n : Nat) → Nat → (Fin n → X) → ℝ
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | n+1, k+1, tape =>
    if tape 0 ∈ matched then
      if tape 0 ∈ ok then w (n+1) (k+1) (tape 0)
      else reward n k (fun i => tape i.succ)
    else reward n (k+1) (fun i => tape i.succ)

theorem indicator (n k : Nat) (tape : Fin n → X) :
    reward matched ok (fun _ _ _ => 1) n k tape =
      if exhausted (OfferScan.visit matched ok) n k () tape then 0 else 1 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [reward, exhausted, OfferScan.visit]
      by_cases m : tape 0 ∈ matched
      · by_cases h : tape 0 ∈ ok <;> simp [m, h, ih]
      · simp [m, ih]

variable [Fintype X]

def immediate (n k : Nat) : ℝ := 𝔼 x, if x ∈ ok then w n k x else 0

structure Valid : Prop where
  nonneg : ∀ n k x, 0 ≤ w n k x
  mono : Monotone fun z : Nat × Nat => immediate ok w z.1 z.2

/-- In particular, the accepted answer may determine the entire weight. -/
theorem valid_answer (g : X → ℝ) (pos : ∀ x, 0 ≤ g x) :
    Valid ok (fun _ _ => g) :=
  ⟨fun _ _ => pos, fun _ _ _ => le_rfl⟩

def bill (r : ℝ) (n k : Nat) : ℝ :=
  𝔼 tape, reward matched ok w n k tape * r ^ spent matched ok n k tape

variable {matched ok w} [Nonempty X]

theorem bill_step (sub : ok ⊆ matched) (w : Nat → Nat → X → ℝ) (r : ℝ) (n k : Nat) :
    bill matched ok w r (n+1) (k+1) =
      r * (immediate ok w (n+1) (k+1) +
        (1 - mass matched) * bill matched ok w r n (k+1) +
        (mass matched - mass ok) * bill matched ok w r n k) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  let f (tape : Fin (n+1) → X) := reward matched ok w (n+1) (k+1) tape *
    r ^ spent matched ok (n+1) (k+1) tape
  have eq := Fintype.expect_equiv e (f ∘ e) f (fun _ => rfl)
  have prob (s : Finset X) : (𝔼 x, if x ∈ s then (1 : ℝ) else 0) = mass s := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole, mass]
    simp
  let u := bill matched ok w r n (k+1)
  let v := bill matched ok w r n k
  change (𝔼 tape, f tape) = _
  rw [← eq, ← univ_product_univ, expect_product]
  calc
    _ = 𝔼 x, r * ((if x ∈ ok then w (n+1) (k+1) x else 0) +
        (1 - (if x ∈ matched then 1 else 0)) * u +
        ((if x ∈ matched then 1 else 0) - (if x ∈ ok then 1 else 0)) * v) := by
      apply expect_congr rfl
      intro x _
      simp only [Function.comp_apply, f, reward, spent, e, Fin.consEquiv, Equiv.coe_fn_mk,
        Fin.cons_zero, Fin.cons_succ, pow_add, pow_one]
      by_cases h : x ∈ ok
      · simp [h, sub h, mul_comm]
      · by_cases m : x ∈ matched <;>
          simp [h, m, u, v, bill, mul_left_comm _ r, ← mul_expect]
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, expect_add_distrib, ← expect_mul, ← expect_mul,
        expect_sub_distrib, expect_sub_distrib, prob, prob, Fintype.expect_const]
      rfl

omit [DecidableEq X] in
private theorem masses (sub : ok ⊆ matched) :
    0 ≤ 1 - mass matched ∧ 0 ≤ mass matched - mass ok := by
  have m : mass matched ≤ 1 := by
    rw [mass, div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α := X))), one_mul]
    exact_mod_cast card_le_univ matched
  exact ⟨sub_nonneg.mpr m, sub_nonneg.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity))⟩

omit [Nonempty X] in
private theorem nonneg (good : Valid ok w) (n k : Nat) :
    0 ≤ bill matched ok w 1 n k := by
  refine expect_nonneg fun tape _ => ?_
  rw [one_pow, mul_one]
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      rw [reward]
      split
      · split
        · exact good.nonneg _ _ _
        · exact ih _ _ (mem_univ _)
      · exact ih _ _ (mem_univ _)

/-- Under the reward weight, success on the next draw has at least its
original mass. This also covers a prefix of weight zero. -/
theorem next (sub : ok ⊆ matched) (good : Valid ok w) (n k : Nat) :
    mass ok * bill matched ok w 1 n k ≤ immediate ok w n k := by
  obtain ⟨miss, rejected⟩ := masses sub
  have now (u v : Nat) : 0 ≤ immediate ok w u v := by
    refine expect_nonneg fun x _ => ?_
    split
    · exact good.nonneg _ _ _
    · exact le_rfl
  induction n generalizing k with
  | zero => simpa [bill, reward] using now 0 k
  | succ n ih =>
    cases k with
    | zero => simpa [bill, reward] using now (n+1) 0
    | succ k =>
      have a := (ih (k+1)).trans (good.mono (a := (n,k+1)) (b := (n+1,k+1))
        ⟨Nat.le_succ _, le_rfl⟩)
      have b := (ih k).trans (good.mono (a := (n,k)) (b := (n+1,k+1))
        ⟨Nat.le_succ _, Nat.le_succ _⟩)
      rw [bill_step sub, one_mul]
      linear_combination (1 - mass matched) * a + (mass matched - mass ok) * b

/-- A scalar geometric price bound still holds on weighted successes of
the finite two-limit scan. There is no division by the issue probability. -/
theorem estimate (sub : ok ⊆ matched) (good : Valid ok w) {r q : ℝ}
    (hr : 0 ≤ r) (hq : 1 ≤ q) (gate : r * (mass ok + (1 - mass ok) * q) ≤ q)
    (n k : Nat) :
    bill matched ok w r n k ≤ q * bill matched ok w 1 n k := by
  obtain ⟨miss, rejected⟩ := masses sub
  induction n generalizing k with
  | zero => simp [bill, reward]
  | succ n ih =>
    cases k with
    | zero => simp [bill, reward]
    | succ k =>
      let u := bill matched ok w 1 (n+1) (k+1)
      calc
        _ ≤ r * (q * u - (q-1) * immediate ok w (n+1) (k+1)) := by
          unfold u
          rw [bill_step sub, bill_step sub]
          apply mul_le_mul_of_nonneg_left _ hr
          linear_combination (1 - mass matched) * ih (k+1) + (mass matched - mass ok) * ih k
        _ ≤ r * (q * u - (q-1) * (mass ok * u)) := by
          apply mul_le_mul_of_nonneg_left _ hr
          exact sub_le_sub_left (mul_le_mul_of_nonneg_left (next sub good _ _)
            (sub_nonneg.mpr hq)) _
        _ = r * (mass ok + (1 - mass ok) * q) * u := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right gate (nonneg good _ _)

#print axioms indicator
#print axioms bill_step
#print axioms next
#print axioms estimate
end
end Uniform2752.Offers.Issued
