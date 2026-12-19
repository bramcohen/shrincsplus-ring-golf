import Uniform2754HighSourceOrderedEventClos
/-!
Total mass of the marginal majorant (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `Wc_sum` : `sum over c of Wc m x c = 2^m` (every path ends somewhere).
* `Ubar_sum` : `sum over c of Ubar s c = sum over a < s of PiP a s * (|roots a| * 2^(s-a))`.
* `Ubar_pair_le` : `sum over x of Ubar s x * Ubar s (sh x) <= M * sum over a < s of PiP a s * (|roots a| * 2^(s-a))`
  where `M` is the uniform bound of `Ubar_le_unif` (the vertex-pair sum is the mass times the largest marginal, i.e. the mass squared over 2049 up to rounding).
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem Wc_sum (m : ℕ) (x : Site) : ∑ c, Wc m x c = 2 ^ m := by
  unfold Wc
  rw [Finset.sum_comm]
  have h : ∀ u ∈ Finset.range (2 ^ m),
      ∑ c : Site, (if (2 ^ m * x.val + u) % 2049 = c.val then (1 : ℚ) else 0) = 1 := by
    intro u _
    have hlt : (2 ^ m * x.val + u) % 2049 < 2049 := Nat.mod_lt _ (by norm_num)
    rw [Finset.sum_eq_single (⟨(2 ^ m * x.val + u) % 2049, hlt⟩ : Site)]
    · simp
    · intro c _ hc
      have : ¬ (2 ^ m * x.val + u) % 2049 = c.val := fun h' =>
        hc (Fin.ext h'.symm)
      simp [this]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  rw [Finset.sum_congr rfl h]
  simp

theorem Ubar_sum (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) :
    ∑ c, Ubar q r F roots s c =
      ∑ a ∈ Finset.range s, PiP q r F a s * (((roots a).card : ℚ) * 2 ^ (s - a)) := by
  simp only [Ubar_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  rw [Finset.sum_congr rfl (fun x _ => Wc_sum (s - a) x)]
  simp

theorem Ubar_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    (s : ℕ) (c : Site) : 0 ≤ Ubar q r F roots s c := by
  rw [Ubar_eq]
  refine Finset.sum_nonneg fun a _ => mul_nonneg (PiP_nonneg hr a s) (Finset.sum_nonneg fun x _ => ?_)
  unfold Wc
  exact Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num

theorem Ubar_pair_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    (s : ℕ) (M : ℚ) (hM : ∀ c, Ubar q r F roots s c ≤ M) :
    ∑ x, Ubar q r F roots s x * Ubar q r F roots s (sh x) ≤
      M * ∑ a ∈ Finset.range s, PiP q r F a s * (((roots a).card : ℚ) * 2 ^ (s - a)) := by
  rw [← Ubar_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (Ubar_nonneg hr roots s x)

#print axioms Ubar_sum
#print axioms Ubar_pair_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
