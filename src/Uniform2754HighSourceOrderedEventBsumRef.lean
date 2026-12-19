import Uniform2754HighSourceOrderedEventRootHit
/-!
The refined first-order bound (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `T2_le` : `sum_x Ubar s x * Ubar s (sh x) <= B2 s` (pairs of trees, `PB` of the root geometry).
* `T3_le` : `sum_x Dsum s x (sh x) <= B3 s` (merged pairs from one source site, zero below depth 11).
* `Bsum'` and `E1R_le'` : `E1R N <= sum_(s <= N) Bsum' s`, all terms explicit in `PiP`, `|roots a|`, `Wb`, `PB`.
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def Ez (m : ℕ) : ℚ := if m ≤ 10 then 0 else Wb m * 2 ^ m

theorem Ez_nonneg (m : ℕ) : 0 ≤ Ez m := by
  unfold Ez
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Wb_nonneg _) (by positivity)

theorem Ipair_same_le (m : ℕ) (y : Site) : Ipair m m y y ≤ Ez m := by
  unfold Ez
  by_cases hm : m ≤ 10
  · rw [if_pos hm]
    exact le_of_eq (Finset.sum_eq_zero fun x _ => Wc_pair_same_zero hm y x)
  · rw [if_neg hm]
    exact Ipair_le_a m m y y

def B2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) : ℚ :=
  ∑ a ∈ Finset.range s, PiP q r F a s * (((roots a).card : ℚ) *
    ∑ a' ∈ Finset.range s, PiP q r F a' s * (((roots a').card : ℚ) * PB s (a - 1) (a' - 1)))

def massU (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (j : ℕ) : ℚ :=
  ∑ a ∈ Finset.range j, PiP q r F a j * (((roots a).card : ℚ) * 2 ^ (j - a))

def B3 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (s + 1), PiP q r F j s ^ 2 * (massU q r F roots j * Ez (s - j))

section Bs
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅) (hr : ∀ a, roots (a + 1) ⊆ {rt path bit a})

include hp hr0 hr in
theorem T2_le {q : ℚ} {r F : ℕ → ℚ} (hr' : RatesOK q r F) (s : ℕ) :
    ∑ x, Ubar q r F roots s x * Ubar q r F roots s (sh x) ≤ B2 q r F roots s := by
  rw [Ubar_dot]
  unfold B2
  refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (PiP_nonneg hr' a s)
  have has : a < s := Finset.mem_range.mp ha
  have hz : ∀ z ∈ roots a, ∑ x, Wc (s - a) z x * Ubar q r F roots s (sh x) ≤
      ∑ a' ∈ Finset.range s, PiP q r F a' s * (((roots a').card : ℚ) * PB s (a - 1) (a' - 1)) := by
    intro z hz
    obtain ⟨i, rfl, rfl⟩ := root_mem path bit roots hr0 hr hz
    rw [Ubar_dot_sh]
    refine Finset.sum_le_sum fun a' ha' => mul_le_mul_of_nonneg_left ?_ (PiP_nonneg hr' a' s)
    have has' : a' < s := Finset.mem_range.mp ha'
    calc ∑ z' ∈ roots a', Ipair (s - (i + 1)) (s - a') (rt path bit i) z' ≤
          ∑ z' ∈ roots a', PB s (i + 1 - 1) (a' - 1) := by
          refine Finset.sum_le_sum fun z' hz' => ?_
          obtain ⟨i', rfl, rfl⟩ := root_mem path bit roots hr0 hr hz'
          have h1 := Ipair_rt_le path bit hp (s := s) (i := i) (i' := i') (by omega) (by omega)
          simpa only [Nat.add_sub_cancel] using h1
      _ = ((roots a').card : ℚ) * PB s (i + 1 - 1) (a' - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ z ∈ roots a, ∑ x, Wc (s - a) z x * Ubar q r F roots s (sh x) ≤
        ∑ z ∈ roots a, ∑ a' ∈ Finset.range s, PiP q r F a' s *
          (((roots a').card : ℚ) * PB s (a - 1) (a' - 1)) := Finset.sum_le_sum hz
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Bs

theorem T3_le {q : ℚ} {r F : ℕ → ℚ} (hr' : RatesOK q r F) (roots : ℕ → Finset Site) (s : ℕ) :
    ∑ x, Dsum q r F roots s x (sh x) ≤ B3 q r F roots s := by
  have h1 : ∀ x : Site, Dsum q r F roots s x (sh x) =
      ∑ j ∈ Finset.range (s + 1), PiP q r F j s ^ 2 *
        ∑ y, Ubar q r F roots j y * (Wc (s - j) y x * Wc (s - j) y (sh x)) :=
    fun x => Dsum_eq roots s x (sh x)
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  unfold B3
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.sum_comm]
  have h2 : ∀ y : Site, ∑ x, Ubar q r F roots j y * (Wc (s - j) y x * Wc (s - j) y (sh x)) =
      Ubar q r F roots j y * Ipair (s - j) (s - j) y y := by
    intro y
    rw [← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl (fun y _ => h2 y)]
  calc ∑ y, Ubar q r F roots j y * Ipair (s - j) (s - j) y y ≤
        ∑ y, Ubar q r F roots j y * Ez (s - j) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (Ipair_same_le _ y) (Ubar_nonneg hr' roots j y)
    _ = massU q r F roots j * Ez (s - j) := by
        rw [← Finset.sum_mul, Ubar_sum]
        rfl

def Bsum' (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℚ) (s : ℕ) : ℚ :=
  a * (((roots s).card : ℚ) * B1 q r F roots s) +
    b * (B2 q r F roots s + B3 q r F roots s + ((roots s).card : ℚ) * B4 q r F roots s +
      ((roots s).card : ℚ) * B4 q r F roots s)

section Fin
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅) (hr : ∀ a, roots (a + 1) ⊆ {rt path bit a})

include hp hr0 hr in
theorem Bsum_le' {q : ℚ} {r F : ℕ → ℚ} (hr' : RatesOK q r F) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : ℕ) : Bsum q r F roots a b (roots s) s ≤ Bsum' q r F roots a b s := by
  unfold Bsum Bsum'
  refine add_le_add (mul_le_mul_of_nonneg_left (T1_le path bit hp roots hr0 hr hr' s) ha) ?_
  refine mul_le_mul_of_nonneg_left ?_ hb
  simp only [Finset.sum_add_distrib]
  have t2 := T2_le path bit hp roots hr0 hr hr' s
  have t3 := T3_le hr' roots s
  have t4 := T4_le path bit hp roots hr0 hr hr' s
  have t5 := T5_le path bit hp roots hr0 hr hr' s
  have t6 := T6_eq path bit roots hr0 hr s
  linarith

include hp hr0 hr in
theorem E1R_le' {q : ℚ} {r F : ℕ → ℚ} (hr' : RatesOK q r F) {a b : ℕ → ℚ}
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (N : ℕ) :
    E1R q r F roots a b N ≤ ∑ s ∈ Finset.range (N + 1), Bsum' q r F roots (a s) (b s) s :=
  le_trans (E1R_le hr' roots ha hb N)
    (Finset.sum_le_sum fun s _ => Bsum_le' path bit hp roots hr0 hr hr' (ha s) (hb s) s)

end Fin

#print axioms T2_le
#print axioms T3_le
#print axioms E1R_le'
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
