import Uniform2754HighSourceOrderedEventSetRec
/-!
The exact normalised set recursion (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

With `w t = q r t`, a price `F` (`F 46 = w 46`, `F t = (w t + F (t+1))^2` for `t < 46`), `kappa t = w t + F (t+1)`, `m Y = 2 |Y| - |kids Y|` (the number of merged child pairs):

* `Dn n t Y = kappa^(-m Y) * sum over A subset of kids Y of pi(A) * Dn (n-1) (t+1) (kids Y \ A)`, `pi(A) = w^|A| F'^(|K|-|A|) / kappa^|K|`, a probability on the subsets (sums to 1): `Dn` is the expectation over the cover distribution of `prod kappa^(-m)`.
* `Vrec_eq_norm` : `Vrec q r n t Y = F t ^ |Y| * Dn n t Y` when `t + n = 46`, under positivity of `w t + F (t+1)` on the dates used.

The cover distribution `pi` depends only on the rates `r`, `q`, the dates and the sets; it does not depend on the target.  ASSUMPTION for the target average: the rates `r` and the classes `Cls` do not depend on the target `x`; then the average over `x` of `Dn` is `E_x E_pi` and the two expectations can be swapped (the sets `Y_s` along the cover depend on `x` only through the positions of the roots).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
noncomputable section

theorem card_kids_le (Y : Finset Site) : (kids Y).card ≤ 2 * Y.card := by
  have h : (Y ×ˢ (Finset.univ : Finset Bool)).card = 2 * Y.card := by
    rw [Finset.card_product]
    simp [mul_comm]
  calc (kids Y).card ≤ (Y ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = 2 * Y.card := h

/-- The merge count of a set: `2 |Y| - |kids Y|`. -/
def mrg (Y : Finset Site) : ℕ := 2 * Y.card - (kids Y).card

/-- The normalised price (expectation over the cover distribution of `prod kappa^(-m)`). -/
def Dn (q : ℚ) (r : ℕ → ℚ) (F : ℕ → ℚ) : ℕ → ℕ → Finset Site → ℚ
  | 0, _, _ => 1
  | n + 1, t, Y => ((q * r t + F (t + 1))⁻¹) ^ mrg Y *
      ∑ A ∈ (kids Y).powerset,
        ((q * r t) ^ A.card * F (t + 1) ^ ((kids Y).card - A.card) /
          (q * r t + F (t + 1)) ^ (kids Y).card) * Dn q r F n (t + 1) (kids Y \ A)

theorem Vrec_eq_norm (q : ℚ) (r : ℕ → ℚ) (F : ℕ → ℚ)
    (hF46 : F 46 = q * r 46)
    (hF : ∀ t, t < 46 → F t = (q * r t + F (t + 1)) ^ 2)
    (hpos : ∀ t, t < 46 → q * r t + F (t + 1) ≠ 0) :
    ∀ n t (Y : Finset Site), t + n = 46 → Vrec q r n t Y = F t ^ Y.card * Dn q r F n t Y := by
  intro n
  induction n with
  | zero =>
    intro t Y ht
    have h46 : t = 46 := by omega
    subst h46
    simp [Vrec, Dn, hF46]
  | succ n ih =>
    intro t Y ht
    have htl : t < 46 := by omega
    set K := kids Y with hK
    set κ : ℚ := q * r t + F (t + 1) with hκ
    have hκ0 : κ ≠ 0 := hpos t htl
    have hFt : F t = κ ^ 2 := hF t htl
    have hkle : K.card ≤ 2 * Y.card := card_kids_le Y
    have hm : 2 * Y.card = mrg Y + K.card := by
      show 2 * Y.card = (2 * Y.card - K.card) + K.card
      omega
    have key : F t ^ Y.card * (κ⁻¹) ^ mrg Y = κ ^ K.card := by
      rw [hFt, ← pow_mul, hm, pow_add, inv_pow]
      field_simp
    show ∑ A ∈ K.powerset, (q * r t) ^ A.card * Vrec q r n (t + 1) (K \ A) = _
    show _ = F t ^ Y.card * (κ⁻¹ ^ mrg Y * ∑ A ∈ K.powerset,
        ((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) / κ ^ K.card) *
          Dn q r F n (t + 1) (K \ A))
    rw [← mul_assoc, key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hsub : A ⊆ K := Finset.mem_powerset.mp hA
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    have e : (K \ A).card = K.card - A.card := by omega
    rw [ih (t + 1) (K \ A) (by omega), e]
    have hKne : κ ^ K.card ≠ 0 := pow_ne_zero _ hκ0
    field_simp

#print axioms Vrec_eq_norm
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
