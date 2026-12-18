import Alias29Population
namespace Short2755.Primary.RootGame.Alias29
open Finset Moment
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

abbrev Route (n : ℕ) := Site × (Fin n → Bool)
variable {n : ℕ}
def start (x : Site) : Cursor := (0,x)
variable {H : Type} [Fintype H] (p : Tapes H)

def full (w : Route n) := active p.count advance n (start w.1) w.2
def activations (w : Route n) := entries p.count advance n (start w.1) w.2
def finalCount (w : Route n) := p.count (stop advance n (start w.1) w.2)
def quota (w : Route n) := share p.count advance start (Fintype.card H) n w
theorem quotaNZ (hq : 0 < Fintype.card H) (w : Route n) :
    quota p w ≠ 0 ↔ full p w := by
  unfold quota share full
  rw [← occupied, div_eq_mul_inv, mul_ne_zero_iff]
  simp [hq.ne']

theorem multiplier (w : Route n) (h : full p w) :
    1/quota p w = (Fintype.card H : ℚ) * 2^(activations p w) / finalCount p w := by
  unfold quota share activations finalCount
  rw [exactCredit p.count advance n (start w.1) w.2 h]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The exponent may be any certified upper bound on the actual incoming count. -/
def actual {v : ℚ} (hq : 0 < Fintype.card H) (y : Route 44 → ℚ) (e : Route 44 → ℕ)
    (hz : ∀ w, ¬full p w → y w = 0)
    (hs : ∑ w, y w ≤ v)
    (he : ∀ w, full p w → activations p w ≤ e w) : Account Site Cursor v where
  count := p.count
  child := advance
  root := start
  load := Fintype.card H
  initial := p.allOwners.le
  kept := y
  empty := fun w h => hz w (fun hc => ((quotaNZ p hq w).mpr hc) h)
  subset := hs
  reciprocal := fun w => (Fintype.card H : ℚ) * 2^(e w) / finalCount p w
  covers := by
    intro w
    change 1 / quota p w ≤ _
    by_cases h : full p w
    · rw [multiplier p w h]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (he w h)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have e0 : quota p w = 0 := Classical.byContradiction fun hn => h ((quotaNZ p hq w).mp hn)
    rw [e0,div_zero]
    positivity
#print axioms actual
end
end Short2755.Primary.RootGame.Alias29
