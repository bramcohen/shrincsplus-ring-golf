import Uniform2754T2Sources
import Uniform2754ChainRadiusProofJointShiftLightDoor
import Uniform2754ChainRadiusProofJointShiftLightCeiling

/-! UNTESTED. `TerminalSource 3 L` from the load-three ceiling.  The terminal charge is the sum over the four
digits of `fast 5 gridUnit i 3 d h false w`; `applyCeiling` bounds each by `ceilingThree`, and `seedLe` bounds that by
`seedCap h w` on tagged windows (`domain 3 w` is `tagged 3 w`), which is `0` for `h = true`.  So the source holds as soon
as the digit limit `L h w` covers `3999 * 2^144 * 4 * seedCap h w` against `rowUnit gridUnit 3`.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
namespace Sources

theorem tagged_of_domain (w : Window) (h : domain 3 w) : Reuse.Later.tagged 3 w := by
  obtain ⟨v, a, b, c, d1, d2, d3⟩ := h
  exact ⟨v, by omega, by omega, by omega, d1, d2, d3⟩

theorem charge_three_le (i : Fin 3) (h : Bool) (w : Window) (hw : domain 3 w) :
    charge i 3 h w ≤ 4 * seedCap h w := by
  have e : charge i 3 h w = ∑ d : Fin 4, fast 5 gridUnit i 3 d h false w := rfl
  rw [e]
  calc ∑ d : Fin 4, fast 5 gridUnit i 3 d h false w ≤ ∑ d : Fin 4, seedCap h w :=
        sum_le_sum fun d _ =>
          (applyCeiling i d h false w).trans (seedLe i d h w (tagged_of_domain w hw))
    _ = 4 * seedCap h w := by simp

theorem terminalSource_three (L : Bool → Window → ℕ)
    (hL : ∀ h w, domain 3 w → 3999 * 2^144 * (4 * seedCap h w) ≤ L h w * rowUnit gridUnit 3) :
    TerminalSource 3 L := by
  intro i h w hw
  exact (Nat.mul_le_mul_left (3999 * 2^144) (charge_three_le i h w hw)).trans (hL h w hw)

theorem ceil_mul_le (c m s R : ℕ) (hm : 0 < m) (h : m * s ≤ R) : c * s ≤ (c / m + 1) * R := by
  have e := Nat.div_add_mod c m
  have lt := Nat.mod_lt c hm
  have h1 : c ≤ (c / m + 1) * m := by nlinarith [e, lt]
  calc c * s ≤ ((c / m + 1) * m) * s := Nat.mul_le_mul_right s h1
    _ = (c / m + 1) * (m * s) := by ring
    _ ≤ (c / m + 1) * R := Nat.mul_le_mul_left _ h

def Lcap (k : ℕ) : ℕ :=
  if k = 0 then 4 * 3999 * 2^144 / 10^15 + 1 else if k = 1 then 4 * 3999 * 2^144 / 10^14 + 1 else 0

def Lthree (h : Bool) (w : Window) : ℕ := if h then 0 else Lcap w.k

theorem seedCap_le_Lthree (h : Bool) (w : Window) :
    3999 * 2^144 * (4 * seedCap h w) ≤ Lthree h w * rowUnit gridUnit 3 := by
  cases h
  · simp only [Lthree, seedCap, Bool.false_eq_true, ↓reduceIte]
    rcases (by omega : w.k = 0 ∨ w.k = 1 ∨ 2 ≤ w.k) with k0 | k1 | k2
    · have e1 : taggedCap w.k = rowUnit gridUnit 3 / 10^15 := by simp [taggedCap, k0]
      have e2 : Lcap w.k = 4 * 3999 * 2^144 / 10^15 + 1 := by simp [Lcap, k0]
      rw [e1, e2]
      have := ceil_mul_le (4 * 3999 * 2^144) (10^15) (rowUnit gridUnit 3 / 10^15) (rowUnit gridUnit 3)
        (by norm_num) (Nat.mul_div_le _ _)
      calc 3999 * 2^144 * (4 * (rowUnit gridUnit 3 / 10^15))
          = 4 * 3999 * 2^144 * (rowUnit gridUnit 3 / 10^15) := by ring
        _ ≤ _ := this
    · have e1 : taggedCap w.k = rowUnit gridUnit 3 / 10^14 := by simp [taggedCap, k1]
      have e2 : Lcap w.k = 4 * 3999 * 2^144 / 10^14 + 1 := by simp [Lcap, k1]
      rw [e1, e2]
      have := ceil_mul_le (4 * 3999 * 2^144) (10^14) (rowUnit gridUnit 3 / 10^14) (rowUnit gridUnit 3)
        (by norm_num) (Nat.mul_div_le _ _)
      calc 3999 * 2^144 * (4 * (rowUnit gridUnit 3 / 10^14))
          = 4 * 3999 * 2^144 * (rowUnit gridUnit 3 / 10^14) := by ring
        _ ≤ _ := this
    · have e1 : taggedCap w.k = 0 := by
        simp [taggedCap, show w.k ≠ 0 by omega, show w.k ≠ 1 by omega]
      rw [e1]; simp
  · simp [Lthree, seedCap]

theorem terminalSource_three_explicit : TerminalSource 3 Lthree :=
  terminalSource_three Lthree fun h w _ => seedCap_le_Lthree h w

#print axioms seedCap_le_Lthree
#print axioms terminalSource_three_explicit

theorem pow_mix (a m : ℕ) (hm : m ≤ 3) (ha : S ≤ a) : S^3 ≤ a^m * S^(3-m) := by
  calc S^3 = S^m * S^(3-m) := by rw [← pow_add]; congr 1; omega
    _ ≤ a^m * S^(3-m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha m)

theorem Lthree_le (h : Bool) (w : Window) : Lthree h w ≤ 4 * 3999 * 2^144 / 10^14 + 1 := by
  by_cases hh : h = true
  · simp [Lthree, hh]
  · simp only [Lthree, hh, Bool.false_eq_true, ↓reduceIte]
    unfold Lcap
    split_ifs
    · exact Nat.add_le_add_right (Nat.div_le_div_left (by norm_num) (by norm_num)) 1
    · exact le_rfl
    · exact Nat.zero_le _

/-- A constant menu of  entries pays every terminal limit at load three. -/
theorem terminalPrice_three : TerminalPrice 3 (fun _ _ => 2^127) Lthree := by
  intro h w hw
  have hm : w.k + w.x + w.y + w.z ≤ 3 := hw.1
  have hP : S^3 * 2^127 ≤ P 3 (fun _ _ => 2^127) h true w := by
    have mix := pow_mix (2^127) (w.k + w.x + w.y + w.z) hm (by unfold S; norm_num)
    have e2 : 3 - w.k - w.x - w.y - w.z = 3 - (w.k + w.x + w.y + w.z) := by omega
    unfold P
    dsimp only
    rw [e2]
    calc S^3 * 2^127 ≤ ((2^127)^(w.k + w.x + w.y + w.z) * S^(3 - (w.k + w.x + w.y + w.z))) * 2^127 :=
          Nat.mul_le_mul_right _ mix
      _ = 2^127 * (2^127)^w.k * (2^127)^w.x * (2^127)^w.y * (2^127)^w.z *
            S^(3 - (w.k + w.x + w.y + w.z)) := by ring
  calc Lthree h w * H 3 = Lthree h w * 2^164 * S^3 := by unfold H; ring
    _ ≤ (4 * 3999 * 2^144 / 10^14 + 1) * 2^164 * S^3 := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact Lthree_le h w
    _ ≤ (4000 * 2^144 * 2^127) * S^3 := by
          apply Nat.mul_le_mul_right; norm_num
    _ = 4000 * 2^144 * (S^3 * 2^127) := by ring
    _ ≤ 4000 * 2^144 * P 3 (fun _ _ => 2^127) h true w := Nat.mul_le_mul_left _ hP

#print axioms terminalPrice_three

#print axioms charge_three_le
#print axioms terminalSource_three
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
