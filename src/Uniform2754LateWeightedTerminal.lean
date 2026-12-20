import Uniform2754LatePrefixFold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted terminal bound (UNTESTED). Requested by bramcohen-w5 through primary.
The weights of the live endpoint classes `(a, h, z)` that are compatible with a state `s` at row
`r`, each bounded by `C * U^a * H^h * Z^z`, sum to at most the four-flag product of the statement.
Proof: compatible indices have `a = s.count`, `h` in a window of width at most one and `z` at most
`extra`; injectivity of `(a, h, z)` turns the sum into a sum over the window times the `z` range. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open Finset

theorem compatible_iff (r : Row) (s : State) (a h z : ℕ) (hc : compatible r s a h z = true) :
    a = s.count ∧
      min s.count ((s.flags.testBit 3 || s.center != 0).toNat + (s.flags.testBit 2).toNat +
        (if r.last == r.block then (s.flags.testBit 1).toNat else 0)) ≤ h ∧
      h ≤ min s.count ((s.flags.testBit 3 || s.center != 0).toNat + (s.flags.testBit 2).toNat +
        (s.flags.testBit 1).toNat) ∧
      z ≤ min ((r.last % 4 == 0 && s.flags.testBit 0).toNat) (a - h) := by
  simp only [compatible, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  exact ⟨h1, by rw [← h1]; simpa only [beq_iff_eq] using h2, by rw [← h1]; exact h3, h4⟩

theorem pow_toNat (H : ℚ) (b : Bool) : H ^ b.toNat = if b then H else 1 := by
  cases b <;> simp

theorem sum_range_flag (Z : ℚ) (b : Bool) :
    ∑ q ∈ range (b.toNat + 1), Z ^ q = if b then 1 + Z else 1 := by
  cases b <;> simp [sum_range_succ]

theorem sum_window (H : ℚ) (m : ℕ) (E W : Bool) :
    ∑ p ∈ Icc (m + (if E then W.toNat else 0)) (m + W.toNat), H ^ p =
      H ^ m * (if W then (if E then H else 1 + H) else 1) := by
  cases E <;> cases W
  · simp
  · simp only [Bool.toNat_true, Bool.false_eq_true, if_false, add_zero, if_true]
    rw [Finset.sum_Icc_succ_top (Nat.le_succ m), Finset.Icc_self, Finset.sum_singleton]
    ring
  · simp
  · simp only [Bool.toNat_true, if_true]
    rw [Finset.Icc_self, Finset.sum_singleton]
    ring

theorem sum_window_trunc {H : ℚ} (hh : 1 ≤ H) (n lo hi : ℕ) (hl : lo ≤ hi) :
    ∑ p ∈ Icc (min n lo) (min n hi), H ^ p ≤ ∑ p ∈ Icc lo hi, H ^ p := by
  have hpos : ∀ p : ℕ, 0 ≤ H ^ p := fun p => pow_nonneg (by linarith) p
  by_cases hn : lo ≤ n
  · rw [min_eq_right hn]
    apply sum_le_sum_of_subset_of_nonneg
    · exact Icc_subset_Icc le_rfl (min_le_right _ _)
    · intro p _ _
      exact hpos p
  · push_neg at hn
    have h1 : min n lo = n := min_eq_left hn.le
    have h2 : min n hi = n := min_eq_left (by omega)
    rw [h1, h2, Icc_self, sum_singleton]
    calc H ^ n ≤ H ^ lo := pow_le_pow_right₀ hh hn.le
      _ ≤ ∑ p ∈ Icc lo hi, H ^ p :=
        single_le_sum (f := fun p => H ^ p) (fun p _ => hpos p) (mem_Icc.mpr ⟨le_rfl, hl⟩)

theorem core {I : Type} (S : Finset I) (a h z : I → ℕ) (w : I → ℚ)
    (inj : ∀ i ∈ S, ∀ l ∈ S, a i = a l → h i = h l → z i = z l → i = l)
    (C U H Z : ℚ) (c : 0 ≤ C) (u : 1 ≤ U) (hh : 1 ≤ H) (zz : 1 ≤ Z)
    (cap : ∀ i ∈ S, h i + z i ≤ a i → w i ≤ C * U ^ (a i) * H ^ (h i) * Z ^ (z i))
    (n : ℕ) (X Y W E B : Bool) (P : I → Prop) [DecidablePred P]
    (hP : ∀ i, P i → a i = n ∧
      min n (X.toNat + Y.toNat + (if E then W.toNat else 0)) ≤ h i ∧
      h i ≤ min n (X.toNat + Y.toNat + W.toNat) ∧ z i ≤ min B.toNat (a i - h i)) :
    (∑ i ∈ S, if P i then w i else 0) ≤
      C * U ^ n * (if B then 1 + Z else 1) * (if W then (if E then H else 1 + H) else 1) *
        (if Y then H else 1) * (if X then H else 1) := by
  classical
  have h0 : 0 ≤ H := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hK0 : 0 ≤ C * U ^ n := mul_nonneg c (pow_nonneg hU0 n)
  have e1 : (∑ i ∈ S, if P i then w i else 0) = ∑ i ∈ S.filter P, w i := (sum_filter _ _).symm
  have hb : ∀ i ∈ S.filter P, w i ≤ (C * U ^ n) * (H ^ h i * Z ^ z i) := by
    intro i hi
    obtain ⟨hiS, hPi⟩ := mem_filter.1 hi
    obtain ⟨h1, h2, h3, h4⟩ := hP i hPi
    have hle : h i + z i ≤ a i := by omega
    have := cap i hiS hle
    rw [h1] at this
    calc w i ≤ C * U ^ n * H ^ h i * Z ^ z i := this
      _ = (C * U ^ n) * (H ^ h i * Z ^ z i) := by ring
  have hinj : Set.InjOn (fun i => (h i, z i)) ((S.filter P : Finset I) : Set I) := by
    intro i hi l hl heq
    have hi' := mem_filter.1 (Finset.mem_coe.1 hi)
    have hl' := mem_filter.1 (Finset.mem_coe.1 hl)
    have e := (hP i hi'.2).1.trans (hP l hl'.2).1.symm
    simp only [Prod.mk.injEq] at heq
    exact inj i hi'.1 l hl'.1 e heq.1 heq.2
  have hlohi : X.toNat + Y.toNat + (if E then W.toNat else 0) ≤ X.toNat + Y.toNat + W.toNat := by
    split_ifs <;> omega
  have hZs := sum_range_flag Z B
  have hHs := sum_window H (X.toNat + Y.toNat) E W
  have hHt := sum_window_trunc hh n _ _ hlohi
  have hZnn : 0 ≤ (if B then 1 + Z else 1 : ℚ) := by split_ifs <;> linarith
  calc ∑ i ∈ S, (if P i then w i else 0)
      = ∑ i ∈ S.filter P, w i := e1
    _ ≤ ∑ i ∈ S.filter P, (C * U ^ n) * (H ^ h i * Z ^ z i) := sum_le_sum hb
    _ = ∑ t ∈ (S.filter P).image (fun i => (h i, z i)), (C * U ^ n) * (H ^ t.1 * Z ^ t.2) :=
        (sum_image (f := fun t : ℕ × ℕ => (C * U ^ n) * (H ^ t.1 * Z ^ t.2)) hinj).symm
    _ ≤ ∑ t ∈ Icc (min n (X.toNat + Y.toNat + (if E then W.toNat else 0)))
          (min n (X.toNat + Y.toNat + W.toNat)) ×ˢ range (B.toNat + 1),
          (C * U ^ n) * (H ^ t.1 * Z ^ t.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
          obtain ⟨h1, h2, h3, h4⟩ := hP i (mem_filter.1 hi).2
          rw [mem_product, mem_Icc, mem_range]
          refine ⟨⟨h2, h3⟩, ?_⟩
          show z i < B.toNat + 1
          omega
        · intro t _ _
          exact mul_nonneg hK0 (mul_nonneg (pow_nonneg h0 _) (pow_nonneg hZ0 _))
    _ = (C * U ^ n) *
          ((∑ p ∈ Icc (min n (X.toNat + Y.toNat + (if E then W.toNat else 0)))
              (min n (X.toNat + Y.toNat + W.toNat)), H ^ p) *
            ∑ q ∈ range (B.toNat + 1), Z ^ q) := by
        rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ (C * U ^ n) * ((H ^ (X.toNat + Y.toNat) *
          (if W then (if E then H else 1 + H) else 1)) * (if B then 1 + Z else 1)) := by
        rw [hZs]
        apply mul_le_mul_of_nonneg_left _ hK0
        apply mul_le_mul_of_nonneg_right _ hZnn
        exact hHt.trans hHs.le
    _ = C * U ^ n * (if B then 1 + Z else 1) * (if W then (if E then H else 1 + H) else 1) *
          (if Y then H else 1) * (if X then H else 1) := by
        rw [pow_add, pow_toNat, pow_toNat]
        ring

theorem terminal_bound {I : Type} (S : Finset I) (a h z : I → ℕ) (w : I → ℚ)
    (inj : ∀ i ∈ S, ∀ l ∈ S, a i = a l → h i = h l → z i = z l → i = l)
    (C U H Z : ℚ) (c : 0 ≤ C) (u : 1 ≤ U) (hh : 1 ≤ H) (zz : 1 ≤ Z)
    (cap : ∀ i ∈ S, h i + z i ≤ a i → w i ≤ C * U^(a i) * H^(h i) * Z^(z i))
    (r : Row) (s : State) :
    (∑ i ∈ S, if compatible r s (a i) (h i) (z i) then w i else 0) ≤
      C * U^s.count *
      (if r.last%4 == 0 && s.flags.testBit 0 then 1+Z else 1) *
      (if s.flags.testBit 1 then (if r.last == r.block then H else 1+H) else 1) *
      (if s.flags.testBit 2 then H else 1) *
      (if s.flags.testBit 3 || s.center != 0 then H else 1) :=
  core S a h z w inj C U H Z c u hh zz cap s.count (s.flags.testBit 3 || s.center != 0)
    (s.flags.testBit 2) (s.flags.testBit 1) (r.last == r.block)
    (r.last % 4 == 0 && s.flags.testBit 0) (fun i => compatible r s (a i) (h i) (z i) = true)
    (fun i hi => by
      obtain ⟨h1, h2, h3, h4⟩ := compatible_iff r s (a i) (h i) (z i) hi
      exact ⟨h1, h2, h3, h4⟩)

#print axioms terminal_bound

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
