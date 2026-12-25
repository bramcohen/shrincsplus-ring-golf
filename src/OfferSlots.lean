import OfferMoment

/-! A second limit stops the search after a fixed number of matching
but rejected offers. Bound how much this can reduce the price. -/

namespace Uniform2752.Offers
open Finset
open scoped BigOperators
set_option autoImplicit false

variable {X : Type} [DecidableEq X] {matched ok : Finset X}

/-- A match consumes a rejection slot only if it fails the screen.
Every draw costs one block, even if it spends the final slot. -/
def spent (matched ok : Finset X) : (n : Nat) → Nat → (Fin n → X) → Nat
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | n+1, k+1, tape => 1 + if tape 0 ∈ matched then
      if tape 0 ∈ ok then 0 else spent matched ok n k (fun i => tape i.succ)
    else spent matched ok n (k+1) (fun i => tape i.succ)

theorem spent_le (sub : ok ⊆ matched) (n k : Nat) (tape : Fin n → X) :
    spent matched ok n k tape ≤ used ok n tape := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [spent, used]
      apply Nat.add_le_add_left
      by_cases h : tape 0 ∈ matched
      · rw [if_pos h]
        split
        · exact le_rfl
        · exact ih _ _
      · rw [if_neg h, if_neg (mt (@sub _) h)]
        exact ih _ _

theorem spent_mono {wider : Finset X} (sub : ok ⊆ wider) (matched : Finset X)
    (n k : Nat) (tape : Fin n → X) :
    spent matched wider n k tape ≤ spent matched ok n k tape := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      rw [spent, spent]
      apply Nat.add_le_add_left
      by_cases h : tape 0 ∈ matched
      · rw [if_pos h, if_pos h]
        by_cases p : tape 0 ∈ wider
        · rw [if_pos p]
          exact Nat.zero_le _
        · rw [if_neg p, if_neg (mt (@sub _) p)]
          exact ih _ _
      · rw [if_neg h, if_neg h]
        exact ih _ _

variable [Fintype X]

noncomputable def slotPrice (r : ℝ) (matched ok : Finset X) (n k : Nat) : ℝ :=
  𝔼 tape, r ^ spent matched ok n k tape

theorem slotPrice_le (sub : ok ⊆ matched) {r : ℝ} (hr : 1 ≤ r) (n k : Nat) :
    slotPrice r matched ok n k ≤ price r ok n :=
  expect_le_expect fun tape _ => pow_le_pow_right₀ hr (spent_le sub n k tape)

variable [Nonempty X]

/-- Split the head into an acceptance, a nonmatch or a matched rejection. -/
theorem slot_step (sub : ok ⊆ matched) (r : ℝ) (n k : Nat) :
    slotPrice r matched ok (n+1) (k+1) =
      r * (mass ok + (1 - mass matched) * slotPrice r matched ok n (k+1) +
        (mass matched - mass ok) * slotPrice r matched ok n k) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  let f (tape : Fin (n+1) → X) := r ^ spent matched ok (n+1) (k+1) tape
  have eq := Fintype.expect_equiv e (f ∘ e) f (fun _ => rfl)
  have prob (s : Finset X) : (𝔼 a, if a ∈ s then (1 : ℝ) else 0) = mass s := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, mass]
    simp
  let u := slotPrice r matched ok n (k+1)
  let v := slotPrice r matched ok n k
  change (𝔼 tape, f tape) = _
  rw [← eq, ← univ_product_univ, expect_product]
  calc
    _ = 𝔼 a, r * (u + (if a ∈ matched then 1 else 0) * (v-u) +
        (if a ∈ ok then 1 else 0) * (1-v)) := by
      apply expect_congr rfl
      intro a _
      simp only [Function.comp_apply, f, spent, e, Fin.consEquiv, Equiv.coe_fn_mk,
        Fin.cons_zero, Fin.cons_succ, pow_add, pow_one, ← mul_expect]
      by_cases h : a ∈ ok
      · simp [h, sub h]
      · by_cases g : a ∈ matched <;> simp [h, g, u, v, slotPrice]
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
        ← expect_mul, ← expect_mul, prob, prob]
      unfold u v
      ring

/-- A one-step bound discounts the price difference by a factor b for
every available rejection slot. A price of two suffices at zero slots,
since the stopped scan has price one. -/
theorem slot_gap (sub : ok ⊆ matched) {r b : ℝ} (hr : 1 ≤ r) (hb : 0 ≤ b)
    (step : r * ((1 - mass matched) * b + (mass matched - mass ok)) ≤ b)
    (two : ∀ n, price r ok n ≤ 2) (n k : Nat) :
    price r ok n - slotPrice r matched ok n k ≤ b^k := by
  have m : mass matched ≤ 1 := by
    rw [mass, div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α := X))), one_mul]
    exact_mod_cast card_le_univ matched
  have p : mass ok ≤ mass matched :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)
  induction n generalizing k with
  | zero => simpa [price, slotPrice, spent, used] using pow_nonneg hb k
  | succ n ih =>
    cases k with
    | zero =>
      rw [show slotPrice r matched ok (n+1) 0 = 1 by simp [slotPrice, spent], pow_zero]
      linarith [two (n+1)]
    | succ k =>
      rw [price_step, slot_step sub]
      calc
        _ = r * ((1 - mass matched) * (price r ok n - slotPrice r matched ok n (k+1)) +
            (mass matched - mass ok) * (price r ok n - slotPrice r matched ok n k)) := by ring
        _ ≤ r * ((1 - mass matched) * b^(k+1) + (mass matched - mass ok) * b^k) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr m))
            (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr p))) (zero_le_one.trans hr)
        _ = r * ((1 - mass matched) * b + (mass matched - mass ok)) * b^k := by
          rw [pow_succ]; ring
        _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right step (pow_nonneg hb _)

#print axioms spent_le
#print axioms spent_mono
#print axioms slotPrice_le
#print axioms slot_step
#print axioms slot_gap
end Uniform2752.Offers
