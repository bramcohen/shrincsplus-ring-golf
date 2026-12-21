import Uniform2754LightSourceDigit
import Uniform2754LightFeeDenPos

/-! Split the digit comparison into two integer obligations. The first can be
shared by windows with the same row tariff. The second is an arrival dot
product. The scale need only be positive, so each check can pick a dyadic
exponent large enough for its own rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1500000

namespace Sources

def digitArrival (i : Fin 3) (q : ℕ) (w : Window) (x : ℕ) :=
  _root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q)
    (Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q) x

def digitTariff (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (x : ℕ) :=
  ∑ r ∈ range 5, V_r gridUnit i q h j w (x%(q+1)) (x/(q+1)) r

def digitDen (q : ℕ) (w : Window) (x : ℕ) :=
  vDen gridUnit q w (x%(q+1)) (x/(q+1))

def DigitRows (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (limit : ℕ) : Prop :=
  ∃ (scale : ℕ) (price : ℕ → ℕ), 0 < scale ∧
    (∀ x < (q+1)^2, w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q →
      digitTariff i q h j w x * scale ≤ price x * digitDen q w x) ∧
    2^144 * (∑ x ∈ range ((q+1)^2),
      if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then digitArrival i q w x * price x else 0)
      ≤ limit * scale

private theorem ratio_le {a b d p s : ℕ} (hd : 0 < d)
    (hb : b*s ≤ p*d) :
    (a : ℚ) * b / d * s ≤ ↑(a*p : ℕ) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℚ))]
  exact_mod_cast (show a*b*s ≤ a*p*d by
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ hb)

theorem digitRows_compare {i : Fin 3} {q : ℕ} {h j : Bool} {w : Window} {limit : ℕ}
    (rows : DigitRows i q h j w limit) :
    (2 : ℚ)^144 * ∑ x ∈ range ((q+1)^2),
      (if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
        rowRHS gridUnit i q h j w x (feeDen q)
          (fun z d s m r => cachedUpper gridUnit q d z s m r) else 0) ≤ (limit : ℚ) := by
  obtain ⟨scale, price, hs, tariff, dot⟩ := rows
  refine le_of_mul_le_mul_right ?_ (show (0 : ℚ) < scale by exact_mod_cast hs)
  rw [mul_assoc, sum_mul]
  refine le_trans ?_ (show (↑(2^144 * (∑ x ∈ range ((q+1)^2),
      if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then digitArrival i q w x * price x else 0) : ℕ) : ℚ)
      ≤ limit * (scale : ℚ) by exact_mod_cast dot)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) (by positivity)
  by_cases valid : w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q
  · simp only [if_pos valid]
    have hd : 0 < digitDen q w x := by
      have hf := feeDen_pos q
      have hg : 0 < gridUnit := by unfold gridUnit; positivity
      unfold digitDen vDen
      positivity
    have bound := ratio_le (a := digitArrival i q w x) hd (tariff x (mem_range.mp hx) valid)
    unfold digitDen vDen at bound
    simp only [Nat.cast_mul, mul_assoc] at bound
    unfold rowRHS
    simp only [Nat.cast_mul, mul_assoc]
    exact bound
  · simp only [if_neg valid, zero_mul, Nat.cast_zero, le_refl]

theorem terminalSource_of_digitRows (q : ℕ) (L : Bool → Window → ℕ)
    (rows : ∀ i h w, domain q w → DigitRows i q h false w (L h w / 3999)) :
    TerminalSource q L :=
  terminalSource_of_compare q L (feeDen_pos q)
    (fun i h w hw => digitRows_compare (rows i h w hw))

theorem firstSource_of_digitRows (q : ℕ) (L : Window → ℕ)
    (rows : ∀ i w, domain q w → DigitRows i q false true w (L w)) :
    FirstSource q L :=
  firstSource_of_compare q L (feeDen_pos q)
    (fun i w hw => digitRows_compare (rows i w hw))

#print axioms terminalSource_of_digitRows
#print axioms firstSource_of_digitRows
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
