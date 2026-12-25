import IssuedOfferMoment
import Uniform2752CarryPath

/-! Instantiate the weighted search inequality on the strict 256-bit
decoder, at the contest's real signing rate. The requested carry is
fixed before the search. Both stopping counters are arbitrary. -/

namespace Uniform2752.Offers.Issued
open Alias29.Contest ShrincsGolf Finset
open Uniform2752.CountScreen
open Uniform2752.CarryPath (offered selected)
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {i c : Nat}

theorem selected_sub (i c : Nat) : selected i c ⊆ offered i c := by
  intro x h
  obtain ⟨hx, pass⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hx, ?_⟩
  unfold Draw.accept at pass ⊢
  cases e : Draw.decode i (Draw.read x) <;> simp [e] at pass ⊢
  exact pass.1

theorem selected_mass (hi : i < 4) (hc : c < newCT i) :
    mass (selected i c) = (Bridge.chance Bridge.strict i : ℝ) := by
  have count : (selected i c).card =
      2^112 * (Uniform2753.CountScreen.Rates.hits * (data i).screened) :=
    Draw.screened_card hi hc
  rw [mass, count, Fintype.card_bitVec, Bridge.chance, strict_eq, asBridge]
  dsimp only
  push_cast
  norm_num [Uniform2753.CountScreen.Rates.hits, Alt131.KH, Alt131.A]
  ring

private theorem gate (hi : i < 4) (hc : c < newCT i) :
    let q := (Bridge.strict.SR i : ℝ) / 10^10
    let p := mass (selected i c)
    1 ≤ q ∧ blockRate BUDGET_SIGN * (p + (1 - p) * q) ≤ q := by
  have one : 1 ≤ (Bridge.strict.SR i : ℝ) / 10^10 := by
    have check : ∀ j < 4, 10^10 ≤ Bridge.strict.SR j := by decide +kernel
    rw [le_div_iff₀ (by norm_num), one_mul]
    exact_mod_cast check i hi
  have bound := (Rat.cast_le (K := ℝ)).mpr (Bridge.gates_strict i hi).2.2.2.2
  push_cast at bound
  rw [← selected_mass hi hc] at bound
  have p : mass (selected i c) ≤ 1 := by
    rw [mass, div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α := BitVec 256))), one_mul]
    exact_mod_cast card_le_univ _
  have pos : 0 ≤ mass (selected i c) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨one, (mul_le_mul_of_nonneg_right rate_le (add_nonneg pos
    (mul_nonneg (sub_nonneg.mpr p) (zero_le_one.trans one)))).trans ?_⟩
  linear_combination bound

/-- The SR entry pays for one block per draw including the final draw.
Zero reward on exhaustion means that only successful searches contribute
to either side. The reward can use all 256 bits of the accepted answer. -/
theorem strict_bound (hi : i < 4) (hc : c < newCT i)
    {w : Nat → Nat → BitVec 256 → ℝ} (good : Valid (selected i c) w) (n k : Nat) :
    (𝔼 t, reward (offered i c) (selected i c) w n k t *
      blockRate BUDGET_SIGN ^ spent (offered i c) (selected i c) n k t) ≤
    (Bridge.strict.SR i : ℝ) / 10^10 *
      𝔼 t, reward (offered i c) (selected i c) w n k t := by
  obtain ⟨one, limit⟩ := gate hi hc
  have h := estimate (selected_sub i c) good (zero_le_one.trans (blockRate_one _))
    one limit n k
  simpa only [bill, one_pow, mul_one] using h

#print axioms selected_mass
#print axioms strict_bound
end
end Uniform2752.Offers.Issued
