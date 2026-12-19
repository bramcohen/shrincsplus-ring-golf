import Uniform2754HighSourceOrderedEventPath
/-!
The closed form of the marginal majorant (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`PiP a s = prod over j in [a, s) of pp j` : the probability that a vertex stays open along `s - a` levels.
* `Ubar_eq` : `Ubar s c = sum over a < s of PiP a s * sum over x in roots a of Wc (s - a) x c` (each root `x` of date `a` contributes the paths from `x` to `c`, each open with probability `PiP`).
* `Ubar_le_unif` : for EVERY site `c`, `Ubar s c <= sum over a < s of PiP a s * |roots a| * ((2^(s-a) + 2048) / 2049)` (natural division, i.e. `ceil(2^(s-a)/2049)`).
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The probability that a vertex stays open from date `a` to date `s`. -/
def PiP (q : ℚ) (r F : ℕ → ℚ) (a s : ℕ) : ℚ := ∏ j ∈ Finset.Ico a s, pp q r F j

theorem PiP_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (a s : ℕ) : 0 ≤ PiP q r F a s :=
  Finset.prod_nonneg fun j _ => hr.hpp j

theorem PiP_succ (q : ℚ) (r F : ℕ → ℚ) {a s : ℕ} (h : a ≤ s) :
    PiP q r F a (s + 1) = PiP q r F a s * pp q r F s := by
  unfold PiP
  exact Finset.prod_Ico_succ_top h _

theorem PiP_self (q : ℚ) (r F : ℕ → ℚ) (s : ℕ) : PiP q r F s (s + 1) = pp q r F s := by
  unfold PiP
  simp

theorem Ubar_eq (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) :
    ∀ s c, Ubar q r F roots s c =
      ∑ a ∈ Finset.range s, PiP q r F a s * ∑ x ∈ roots a, Wc (s - a) x c := by
  intro s
  induction s with
  | zero => intro c; simp [Ubar]
  | succ s ih =>
    intro c
    have hU : Ubar q r F roots (s + 1) c = pp q r F s * ∑ x, Tm c x *
        (Ubar q r F roots s x + (if x ∈ roots s then 1 else 0)) := rfl
    rw [hU, Finset.sum_range_succ]
    have key : ∀ a ∈ Finset.range s, ∑ x, Tm c x *
        (PiP q r F a s * ∑ x' ∈ roots a, Wc (s - a) x' x) =
        PiP q r F a s * ∑ x' ∈ roots a, ∑ x, Wc (s - a) x' x * Tm c x := by
      intro a _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => by ring
    have hsplit : ∑ x, Tm c x * (Ubar q r F roots s x + (if x ∈ roots s then 1 else 0)) =
        (∑ a ∈ Finset.range s, PiP q r F a s * ∑ x' ∈ roots a, ∑ x, Wc (s - a) x' x * Tm c x) +
          ∑ x ∈ roots s, Tm c x := by
      have e1 : ∀ x : Site, Tm c x * (Ubar q r F roots s x + (if x ∈ roots s then 1 else 0)) =
          (∑ a ∈ Finset.range s, Tm c x * (PiP q r F a s * ∑ x' ∈ roots a, Wc (s - a) x' x)) +
            (if x ∈ roots s then Tm c x else 0) := by
        intro x
        rw [ih x, mul_add, Finset.mul_sum]
        congr 1
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun x _ => e1 x), Finset.sum_add_distrib, Finset.sum_comm,
        Finset.sum_congr rfl key, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsplit, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hle : a ≤ s := (Finset.mem_range.mp ha).le
      rw [PiP_succ q r F hle, show s + 1 - a = (s - a) + 1 by omega]
      have e2 : ∀ x' : Site, Wc ((s - a) + 1) x' c = ∑ y, Wc (s - a) x' y * Tm c y :=
        fun x' => Wc_succ _ x' c
      simp only [e2]
      ring
    · rw [PiP_self, show s + 1 - s = 0 + 1 by omega]
      have e3 : ∀ x' : Site, Wc 0 x' c = if x' = c then 1 else 0 := fun x' => Wc_zero x' c
      have e4 : ∀ x' : Site, Wc (0 + 1) x' c = Tm c x' := by
        intro x'
        rw [Wc_succ]
        simp [Wc_zero]
      simp only [e4]

theorem Ubar_le_unif {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    (s : ℕ) (c : Site) :
    Ubar q r F roots s c ≤ ∑ a ∈ Finset.range s, PiP q r F a s *
      (((roots a).card : ℚ) * (((2 ^ (s - a) + 2048) / 2049 : ℕ) : ℚ)) := by
  rw [Ubar_eq]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (PiP_nonneg hr a s)
  calc ∑ x ∈ roots a, Wc (s - a) x c
      ≤ ∑ x ∈ roots a, (((2 ^ (s - a) + 2048) / 2049 : ℕ) : ℚ) :=
        Finset.sum_le_sum fun x _ => Wc_le _ x c
    _ = ((roots a).card : ℚ) * (((2 ^ (s - a) + 2048) / 2049 : ℕ) : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

#print axioms Ubar_eq
#print axioms Ubar_le_unif
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
