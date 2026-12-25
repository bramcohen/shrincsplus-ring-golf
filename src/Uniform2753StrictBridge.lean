import Uniform2753Bridge
namespace Uniform2753.Bridge
open Alt131 Alias29.SearchCost
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000
def strictNS : ℕ → ℕ | 0 => 3276526144358588275813014649465837 | 1 => 3127270784207558939199338161207618 | 2 => 3124360516055023266339040816760370 | _ => 3141662660077027915844630148661146
def strictQ : ℕ → ℕ | 0 => 3582 | 1 => 20989 | 2 => 3424 | _ => 21809
def strictSR : ℕ → ℕ | 0 => 11867760575 | 1 => 11974504509 | 2 => 11976707271 | _ => 11963683173
def strictChance (i : ℕ) : ℚ := ((KH * strictNS i : ℕ) : ℚ) / 2^144
def strictSkip (i : ℕ) : ℕ := S - (KH * strictNS i * S / 2^144)
def strictTape (i : ℕ) : ℚ := (pwU (strictSkip i) 22 (offers i) : ℚ) / S
def strictReject (i : ℕ) : ℚ := ((newNX i - strictNS i : ℕ) : ℚ) / newNX i
def strictRate (i : ℕ) : ℚ := 1/2^(B i) + (strictQ i / 10^7)^14

theorem strictGates : ∀ i < 4,
    0 < strictNS i ∧ strictNS i ≤ newNX i ∧
    KH * newNX i * newCT i < 2^144 ∧
    0 < 1-ZR*(1-strictChance i) ∧
    ZR*strictChance i ≤ (strictSR i / 10^10)*(1-ZR*(1-strictChance i)) := by decide +kernel

theorem strictChecks : ∀ i < 4,
    strictChance i ≤ 1 ∧ (1-strictChance i)*S ≤ strictSkip i ∧ offers i < 2^22 ∧
    loss i + strictTape i + (strictReject i)^14 ≤ strictRate i ∧
    strictRate i ≤ pL i ∧ pL i * ((2^B i-1 : ℕ) : ℚ) ≤ 1 := by decide +kernel

theorem strictTape_bound {i : ℕ} (hi : i < 4) :
    (1-(strictChance i:ℝ))^(offers i) ≤ (strictTape i : ℝ) := by
  obtain ⟨h1,hb,ht,_⟩ := strictChecks i hi
  have h := (Rat.cast_le (K:=ℝ)).mpr hb
  push_cast at h
  unfold strictTape
  push_cast
  rw [le_div_iff₀ S_pos]
  exact pwU_ge (sub_nonneg.mpr (by exact_mod_cast h1)) h 22 _ ht

theorem strictStage {i : ℕ} (hi : i < 4) :
    (loss i:ℝ) + (1-(strictChance i:ℝ))^(offers i) + (strictReject i:ℝ)^14 ≤ (pL i:ℝ) := by
  obtain ⟨_,_,_,h,h',_⟩ := strictChecks i hi
  have e := (Rat.cast_le (K:=ℝ)).mpr (h.trans h')
  push_cast at e
  exact (add_le_add_left (add_le_add_right (strictTape_bound hi) _) _).trans e

#print axioms strictGates
#print axioms strictStage
end
end Uniform2753.Bridge
