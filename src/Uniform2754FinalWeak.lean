import Uniform2754FinalCases
namespace Short2755.Primary.RootGame.Alias29.External.Final2754
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Short2755.Primary.RootGame.Alias29.External.Wide
theorem smallerNew : Weak.ratio^94 * (1/2/scaled) + Weak.tail ≤ 2/scaled := by decide +kernel

def earlyCharge (a : SetData) (q : ℕ) (w : Row) :=
  if q ≤ 2^48 then 16 * mean a (min q (2^40)+8) + 1/2^344
  else 1/2^367 + 2*(w.cap:ℚ)*mean a (min q (2^40)+w.cap)

theorem early_limit (a : SetData) (base : Clean) (q : ℕ) (low : 1 ≤ q)
    (w : Row) (hw : q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) :
    earlyCharge a q w ≤ q*(1/10/2^127) := by
  unfold earlyCharge
  split
  · have cq : (1:ℚ) ≤ q := by exact_mod_cast low
    have bound : (min q (2^40)+8:ℕ) ≤ 9*q := by omega
    have e := (thin a (min q (2^40)+8) Weak.Nmax (by unfold Weak.Nmax;omega) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((tilted a base le_rfl).trans smallerNew) (by positivity))
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℚ) |>.mpr bound) (by norm_num : (0:ℚ) ≤ 17))
      (by have := scaled_pos; positivity : (0:ℚ) ≤ 2/scaled)
    have e' := e.trans z
    rw [Nat.cast_mul,Nat.cast_ofNat] at e'
    have f : mean a (min q (2^40)+8) ≤ q * (9 * 17 * (2/scaled) / Weak.Nmax) := by
      rw [←mul_div_assoc,le_div_iff₀ (by decide +kernel : (0:ℚ)<Weak.Nmax)]
      linarith only [e']
    have c : 16 * (9 * 17 * (2/scaled) / Weak.Nmax) + 1/2^344 ≤ (1/10/2^127:ℚ) :=
      by decide +kernel
    linarith only [f,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg q),cq]
  · rename_i big
    obtain ⟨h,lo⟩ := hw (by omega)
    have cap := (PrefixMean.numeric w h).1
    have lim := (tilted a base (show min q (2^40)+w.cap ≤ Weak.Nmax by unfold Weak.Nmax;omega)).trans smallerNew
    have fee : 1/2^367 + 2*(w.cap:ℚ)*(2/scaled) ≤ (max w.lo (2^48):ℕ)*(1/10/2^127:ℚ) := by
      simp [tightTable] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left lim (by positivity))).trans
      (fee.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)))

theorem retry_limit {q : ℕ} (low : 1 ≤ q) {x : ℚ} (once : 1-x ≤ 1/2^272)
    {n : ℕ} (hn : n ≤ 2^41) : 1-x^n ≤ allowanceAt q/1000 := by
  have b := one_add_mul_le_pow (show -2 ≤ x-1 by linarith only [once]) n
  rw [show 1+(x-1) = x by ring] at b
  have z : (n : ℚ) ≤ 2^41 := by exact_mod_cast hn
  have c := mul_le_mul_of_nonneg_left once (Nat.cast_nonneg (α:=ℚ) n)
  have l : (1:ℚ) ≤ q := by exact_mod_cast low
  linarith only [z,c,b,l,floor_allowance q]

#print axioms early_limit
#print axioms retry_limit
end
end Short2755.Primary.RootGame.Alias29.External.Final2754
