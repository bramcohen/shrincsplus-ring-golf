import Uniform2754HighSourceOrderedEventMaj
/-!
Path counts (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`Wc m x c` = the number of words `u < 2^m` with `(2^m x + u) mod 2049 = c`, i.e. the number of descent paths of length `m` from the site `x` to the site `c` (the vertices of a tree below a root at `x`).
* `Wc_zero` : `Wc 0 x c = [x = c]`.
* `Wc_succ` : `Wc (m+1) x c = sum_y Wc m x y * Tm c y` (the path-count recursion).
* `Wc_le` : `Wc m x c <= (2^m + 2048) / 2049` (natural division) for EVERY `x`, `c`: a site is reached by at most `ceil(2^m / 2049)` paths.
Rules used: congruences by `Nat.ModEq`, no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The number of paths of length `m` from the site `x` to the site `c`. -/
def Wc (m : ℕ) (x c : Site) : ℚ :=
  ∑ u ∈ Finset.range (2 ^ m), if (2 ^ m * x.val + u) % 2049 = c.val then 1 else 0

theorem Wc_zero (x c : Site) : Wc 0 x c = if x = c then 1 else 0 := by
  unfold Wc
  rw [pow_zero, Finset.sum_range_one, one_mul, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
  by_cases h : x = c
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]

theorem sum_range_two_mul (f : ℕ → ℚ) :
    ∀ n : ℕ, ∑ u ∈ Finset.range (2 * n), f u = ∑ u ∈ Finset.range n, (f (2 * u) + f (2 * u + 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem step_val_mod (n : ℕ) (b : Bool) :
    (2 * (n % 2049) + b.toNat) % 2049 = (2 * n + b.toNat) % 2049 := by
  have h : 2 * (n % 2049) + b.toNat ≡ 2 * n + b.toNat [MOD 2049] :=
    Nat.ModEq.add_right _ (Nat.ModEq.mul_left 2 (Nat.mod_modEq n 2049))
  exact h

theorem Wc_succ (m : ℕ) (x c : Site) : Wc (m + 1) x c = ∑ y, Wc m x y * Tm c y := by
  set yS : ℕ → Site := fun u => ⟨(2 ^ m * x.val + u) % 2049, Nat.mod_lt _ (by norm_num)⟩ with hyS
  have e1 : ∀ u : ℕ, (if (2 ^ (m + 1) * x.val + 2 * u) % 2049 = c.val then (1 : ℚ) else 0) +
      (if (2 ^ (m + 1) * x.val + (2 * u + 1)) % 2049 = c.val then 1 else 0) = Tm c (yS u) := by
    intro u
    have hf : (2 ^ (m + 1) * x.val + 2 * u) % 2049 = (step (yS u) false).val := by
      show _ = (2 * ((2 ^ m * x.val + u) % 2049) + (false : Bool).toNat) % 2049
      rw [step_val_mod]
      congr 1
      simp [pow_succ]
      ring
    have ht : (2 ^ (m + 1) * x.val + (2 * u + 1)) % 2049 = (step (yS u) true).val := by
      show _ = (2 * ((2 ^ m * x.val + u) % 2049) + (true : Bool).toNat) % 2049
      rw [step_val_mod]
      congr 1
      simp [pow_succ]
      ring
    unfold Tm
    rw [hf, ht]
    simp [Fin.ext_iff]
  unfold Wc
  rw [pow_succ, mul_comm (2 ^ m) 2, sum_range_two_mul]
  have e2 : ∀ u ∈ Finset.range (2 ^ m), ((if (2 * 2 ^ m * x.val + 2 * u) % 2049 = c.val then (1 : ℚ) else 0) +
      (if (2 * 2 ^ m * x.val + (2 * u + 1)) % 2049 = c.val then 1 else 0)) = Tm c (yS u) := by
    intro u _
    have := e1 u
    rw [pow_succ, mul_comm (2 ^ m) 2] at this
    exact this
  rw [Finset.sum_congr rfl e2]
  have e3 : ∀ u : ℕ, Tm c (yS u) = ∑ y, (if yS u = y then (1 : ℚ) else 0) * Tm c y := by
    intro u
    simp
  rw [Finset.sum_congr rfl (fun u _ => e3 u), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [hyS, Fin.ext_iff]

theorem shift_count (A K r : ℕ) :
    ((Finset.range A).filter (fun u => (K + u) % 2049 = r)).card ≤ (A + 2048) / 2049 := by
  have h1 : ((Finset.range A).filter (fun u => (K + u) % 2049 = r)).card ≤
      (Finset.range ((A + 2048) / 2049)).card := by
    refine Finset.card_le_card_of_injOn (fun u => u / 2049) ?_ ?_
    · intro u hu
      have hu' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
      refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
      show u / 2049 < (A + 2048) / 2049
      omega
    · intro u hu u' hu' h
      have hu1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hu2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu')).2
      have h2 : K + u ≡ K + u' [MOD 2049] := hu1.trans hu2.symm
      have h3 : u ≡ u' [MOD 2049] := Nat.ModEq.add_left_cancel' K h2
      have h4 : u / 2049 = u' / 2049 := h
      have h5 : u % 2049 = u' % 2049 := h3
      calc u = 2049 * (u / 2049) + u % 2049 := (Nat.div_add_mod u 2049).symm
        _ = 2049 * (u' / 2049) + u' % 2049 := by rw [h4, h5]
        _ = u' := Nat.div_add_mod u' 2049
  simpa using h1

theorem Wc_le (m : ℕ) (x c : Site) : Wc m x c ≤ (((2 ^ m + 2048) / 2049 : ℕ) : ℚ) := by
  unfold Wc
  rw [Finset.sum_boole]
  have h := shift_count (2 ^ m) (2 ^ m * x.val) c.val
  exact_mod_cast h

#print axioms Wc_succ
#print axioms Wc_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
