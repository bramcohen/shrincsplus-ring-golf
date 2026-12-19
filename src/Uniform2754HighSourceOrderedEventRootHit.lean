import Uniform2754HighSourceOrderedEventPairCount
/-!
The root-hit terms of the refined first-order bound (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

Roots: `roots 0 = empty`, `roots (a+1) <= {rt a}` (one root per date, the sibling of the target path).
* `Ubar_dot` : `sum_x Ubar s x * g x = sum_(a<s) PiP a s * sum_(z in roots a) sum_x Wc (s-a) z x * g x`.
* `Ubar_dot_sh` : `sum_x Wc m z x * Ubar s (sh x) = sum_(a<s) PiP a s * sum_(z' in roots a) Ipair m (s-a) z z'`.
* `T1_le` : `sum_(c in roots s) Ubar s c <= |roots s| * B1 s`,  `B1 s = sum_(a<s) PiP a s * (|roots a| * Wl (s-a))`, `Wl m = 0` for `m <= 10`, else `Wb m`.
* `T4_le` : `sum_x Ubar s x * ind (roots s) (sh x) <= |roots s| * B4 s`;  `T5_le` : `sum_x ind (roots s) x * Ubar s (sh x) <= |roots s| * B4 s`, `B4 s = sum_(a<s) PiP a s * (|roots a| * Wl9 (s-a))`, `Wl9 m = 0` for `m <= 9`, else `Wb m`.
* `T6_eq` : `sum_x ind (roots s) x * ind (roots s) (sh x) = 0`.
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def Wl (m : ℕ) : ℚ := if m ≤ 10 then 0 else Wb m
def Wl9 (m : ℕ) : ℚ := if m ≤ 9 then 0 else Wb m

theorem Wl_nonneg (m : ℕ) : 0 ≤ Wl m := by unfold Wl; split_ifs; exact le_rfl; exact Wb_nonneg m
theorem Wl9_nonneg (m : ℕ) : 0 ≤ Wl9 m := by unfold Wl9; split_ifs; exact le_rfl; exact Wb_nonneg m

def B1 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) : ℚ :=
  ∑ a ∈ Finset.range s, PiP q r F a s * (((roots a).card : ℚ) * Wl (s - a))

def B4 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) : ℚ :=
  ∑ a ∈ Finset.range s, PiP q r F a s * (((roots a).card : ℚ) * Wl9 (s - a))

theorem Ubar_dot (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) (g : Site → ℚ) :
    ∑ x, Ubar q r F roots s x * g x =
      ∑ a ∈ Finset.range s, PiP q r F a s * ∑ z ∈ roots a, ∑ x, Wc (s - a) z x * g x := by
  have h1 : ∀ x : Site, Ubar q r F roots s x * g x =
      ∑ a ∈ Finset.range s, PiP q r F a s * ∑ z ∈ roots a, (Wc (s - a) z x * g x) := by
    intro x
    rw [Ubar_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (PiP q r F a s * ·) ?_
  exact Finset.sum_comm

theorem Ubar_dot_sh (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s m : ℕ) (z : Site) :
    ∑ x, Wc m z x * Ubar q r F roots s (sh x) =
      ∑ a ∈ Finset.range s, PiP q r F a s * ∑ z' ∈ roots a, Ipair m (s - a) z z' := by
  have h1 : ∀ x : Site, Wc m z x * Ubar q r F roots s (sh x) =
      ∑ a ∈ Finset.range s, PiP q r F a s * ∑ z' ∈ roots a, (Wc m z x * Wc (s - a) z' (sh x)) := by
    intro x
    rw [Ubar_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (PiP q r F a s * ·) ?_
  rw [Finset.sum_comm]
  rfl

section Roots
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅) (hr : ∀ a, roots (a + 1) ⊆ {rt path bit a})

include hr0 hr in
theorem root_mem {a : ℕ} {x : Site} (hx : x ∈ roots a) : ∃ i, a = i + 1 ∧ x = rt path bit i := by
  cases a with
  | zero => rw [hr0] at hx; exact absurd hx (Finset.notMem_empty _)
  | succ i => exact ⟨i, rfl, Finset.mem_singleton.mp (hr i hx)⟩

include hp hr0 hr in
theorem Wc_root_le {q : ℚ} {r F : ℕ → ℚ} {a s : ℕ} {x c : Site} (has : a < s)
    (hx : x ∈ roots a) (hc : c ∈ roots s) : Wc (s - a) x c ≤ Wl (s - a) := by
  obtain ⟨i, rfl, rfl⟩ := root_mem path bit roots hr0 hr hx
  obtain ⟨k, rfl, rfl⟩ := root_mem path bit roots hr0 hr hc
  unfold Wl
  by_cases hm : k + 1 - (i + 1) ≤ 10
  · rw [if_pos hm]
    have e : k + 1 - (i + 1) = k - i := by omega
    rw [e] at hm ⊢
    exact le_of_eq (Wc_rt_rt_zero path bit hp (by omega) hm)
  · rw [if_neg hm]
    exact Wc_le _ _ _

include hp hr0 hr in
theorem T1_le {q : ℚ} {r F : ℕ → ℚ} (hr' : RatesOK q r F) (s : ℕ) :
    ∑ c ∈ roots s, Ubar q r F roots s c ≤ ((roots s).card : ℚ) * B1 q r F roots s := by
  have h : ∀ c ∈ roots s, Ubar q r F roots s c ≤ B1 q r F roots s := by
    intro c hc
    rw [Ubar_eq]
    unfold B1
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (PiP_nonneg hr' a s)
    have has : a < s := Finset.mem_range.mp ha
    calc ∑ x ∈ roots a, Wc (s - a) x c ≤ ∑ x ∈ roots a, Wl (s - a) :=
          Finset.sum_le_sum fun x hx =>
            Wc_root_le (q := q) (r := r) (F := F) path bit hp roots hr0 hr has hx hc
      _ = ((roots a).card : ℚ) * Wl (s - a) := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ c ∈ roots s, Ubar q r F roots s c ≤ ∑ c ∈ roots s, B1 q r F roots s := Finset.sum_le_sum h
    _ = ((roots s).card : ℚ) * B1 q r F roots s := by rw [Finset.sum_const, nsmul_eq_mul]

theorem ind_le_card (R : Finset Site) (ρ : Site) (h : R ⊆ {ρ}) (y : Site) :
    ind R y ≤ (R.card : ℚ) * (if ρ = y then 1 else 0) := by
  unfold ind
  by_cases hy : y ∈ R
  · have hyr : y = ρ := Finset.mem_singleton.mp (h hy)
    have hc : (1 : ℚ) ≤ R.card := by exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
    rw [if_pos hy, if_pos hyr.symm]
    linarith
  · rw [if_neg hy]
    split_ifs <;> positivity

theorem PB_last {s i i' : ℕ} (hi : i < i') (hs : s - (i' + 1) = 0) :
    PB s i i' ≤ Wl9 (s - (i + 1)) := by
  unfold PB Wl9
  by_cases h9 : s - (i + 1) ≤ 9
  · rw [if_pos (Or.inr ⟨by omega, h9, by omega⟩), if_pos h9]
  · have hz : ¬ ((i = i' ∧ s - (i + 1) ≤ 10) ∨ (i ≠ i' ∧ s - (i + 1) ≤ 9 ∧ s - (i' + 1) ≤ 9)) := by
      rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
      · omega
      · exact h9 h2
    rw [if_neg hz, if_neg h9, hs]
    calc min (Wb 0 * 2 ^ (s - (i + 1))) (Wb (s - (i + 1)) * 2 ^ 0) ≤ Wb (s - (i + 1)) * 2 ^ 0 :=
          min_le_right _ _
      _ = Wb (s - (i + 1)) := by norm_num

theorem PB_first {s i i' : ℕ} (hi : i' < i) (hs : s - (i + 1) = 0) :
    PB s i i' ≤ Wl9 (s - (i' + 1)) := by
  unfold PB Wl9
  by_cases h9 : s - (i' + 1) ≤ 9
  · rw [if_pos (Or.inr ⟨by omega, by omega, h9⟩), if_pos h9]
  · have hz : ¬ ((i = i' ∧ s - (i + 1) ≤ 10) ∨ (i ≠ i' ∧ s - (i + 1) ≤ 9 ∧ s - (i' + 1) ≤ 9)) := by
      rintro (⟨h1, _⟩ | ⟨_, _, h2⟩)
      · omega
      · exact h9 h2
    rw [if_neg hz, if_neg h9, hs]
    calc min (Wb (s - (i' + 1)) * 2 ^ 0) (Wb 0 * 2 ^ (s - (i' + 1))) ≤ Wb (s - (i' + 1)) * 2 ^ 0 :=
          min_le_left _ _
      _ = Wb (s - (i' + 1)) := by norm_num

theorem PB_nonneg (s i i' : ℕ) : 0 ≤ PB s i i' := by
  unfold PB
  split_ifs
  · exact le_rfl
  · exact le_min (mul_nonneg (Wb_nonneg _) (by positivity)) (mul_nonneg (Wb_nonneg _) (by positivity))

include hp hr0 hr in
theorem T4_le {q : ℚ} {r F : ℕ → ℚ} (hr' : RatesOK q r F) (s : ℕ) :
    ∑ x, Ubar q r F roots s x * ind (roots s) (sh x) ≤
      ((roots s).card : ℚ) * B4 q r F roots s := by
  cases s with
  | zero =>
    rw [hr0]
    simp [ind, B4]
  | succ k =>
    set ρ := rt path bit k with hρ
    have hle : ∀ x : Site, Ubar q r F roots (k + 1) x * ind (roots (k + 1)) (sh x) ≤
        ((roots (k + 1)).card : ℚ) * (Ubar q r F roots (k + 1) x * Wc 0 ρ (sh x)) := by
      intro x
      have := mul_le_mul_of_nonneg_left (ind_le_card (roots (k + 1)) ρ (hr k) (sh x))
        (Ubar_nonneg hr' roots (k + 1) x)
      rw [Wc_zero]
      calc Ubar q r F roots (k + 1) x * ind (roots (k + 1)) (sh x) ≤
          Ubar q r F roots (k + 1) x * (((roots (k + 1)).card : ℚ) * (if ρ = sh x then 1 else 0)) := this
        _ = _ := by ring
    refine le_trans (Finset.sum_le_sum fun x _ => hle x) ?_
    rw [← Finset.mul_sum, Ubar_dot]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    unfold B4
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (PiP_nonneg hr' a _)
    calc ∑ z ∈ roots a, ∑ x, Wc (k + 1 - a) z x * Wc 0 ρ (sh x) ≤ ∑ z ∈ roots a, Wl9 (k + 1 - a) := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨i, rfl, rfl⟩ := root_mem path bit roots hr0 hr hz
          have hik : i < k := by have := Finset.mem_range.mp ha; omega
          have h1 := Ipair_rt_le path bit hp (s := k + 1) (i := i) (i' := k) (by omega) (by omega)
          have h2 := PB_last (s := k + 1) (i := i) (i' := k) hik (by omega)
          rw [Nat.sub_self] at h1
          unfold Ipair at h1
          exact le_trans h1 h2
      _ = ((roots a).card : ℚ) * Wl9 (k + 1 - a) := by rw [Finset.sum_const, nsmul_eq_mul]

include hp hr0 hr in
theorem T5_le {q : ℚ} {r F : ℕ → ℚ} (hr' : RatesOK q r F) (s : ℕ) :
    ∑ x, ind (roots s) x * Ubar q r F roots s (sh x) ≤
      ((roots s).card : ℚ) * B4 q r F roots s := by
  cases s with
  | zero =>
    rw [hr0]
    simp [ind, B4]
  | succ k =>
    set ρ := rt path bit k with hρ
    have hle : ∀ x : Site, ind (roots (k + 1)) x * Ubar q r F roots (k + 1) (sh x) ≤
        ((roots (k + 1)).card : ℚ) * (Wc 0 ρ x * Ubar q r F roots (k + 1) (sh x)) := by
      intro x
      have := mul_le_mul_of_nonneg_right (ind_le_card (roots (k + 1)) ρ (hr k) x)
        (Ubar_nonneg hr' roots (k + 1) (sh x))
      rw [Wc_zero]
      calc ind (roots (k + 1)) x * Ubar q r F roots (k + 1) (sh x) ≤
          (((roots (k + 1)).card : ℚ) * (if ρ = x then 1 else 0)) * Ubar q r F roots (k + 1) (sh x) := this
        _ = _ := by ring
    refine le_trans (Finset.sum_le_sum fun x _ => hle x) ?_
    rw [← Finset.mul_sum, Ubar_dot_sh]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    unfold B4
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (PiP_nonneg hr' a _)
    calc ∑ z ∈ roots a, Ipair 0 (k + 1 - a) ρ z ≤ ∑ z ∈ roots a, Wl9 (k + 1 - a) := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨i, rfl, rfl⟩ := root_mem path bit roots hr0 hr hz
          have hik : i < k := by have := Finset.mem_range.mp ha; omega
          have h1 := Ipair_rt_le path bit hp (s := k + 1) (i := k) (i' := i) (by omega) (by omega)
          have h2 := PB_first (s := k + 1) (i := k) (i' := i) hik (by omega)
          have e : k + 1 - (k + 1) = 0 := by omega
          rw [e] at h1
          exact le_trans h1 h2
      _ = ((roots a).card : ℚ) * Wl9 (k + 1 - a) := by rw [Finset.sum_const, nsmul_eq_mul]

include hr0 hr in
theorem T6_eq (s : ℕ) : ∑ x, ind (roots s) x * ind (roots s) (sh x) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold ind
  by_cases hx : x ∈ roots s
  · by_cases hy : sh x ∈ roots s
    · exfalso
      cases s with
      | zero => rw [hr0] at hx; exact Finset.notMem_empty _ hx
      | succ k =>
        have h1 := Finset.mem_singleton.mp (hr k hx)
        have h2 := Finset.mem_singleton.mp (hr k hy)
        exact sh_ne x (h2.trans h1.symm)
    · simp [hy]
  · simp [hx]

end Roots

#print axioms T1_le
#print axioms T4_le
#print axioms T5_le
#print axioms T6_eq
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
