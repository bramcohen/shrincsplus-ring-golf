import Alias29ContactsPairCapNat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

def rises (f : ℕ → ℚ) := ∀ r, f r ≤ f (r+1)
def validRates (L : List ℕ) := ∀ j ∈ L,j≤16
def curve (k : ℕ) (i : Bool) (r : ℕ) := (cellInt k i r : ℚ)/cellDen

theorem risingCell (k : ℕ) (i : Bool) : rises (curve k i) := by
  intro r
  unfold curve
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  by_cases p : k≥4 ∨ r≥4
  · have t : k≥4 ∨ r+1≥4 := by omega
    unfold cellInt
    rw [if_pos p,if_pos t]
  have x : k<4 := by omega
  have y : r<4 := by omega
  interval_cases k <;> interval_cases r <;> cases i <;> decide

theorem laterRises {f : ℕ → ℚ} (hf : rises f) {L : List ℕ} (ok : validRates L) :
    rises (laterCost f L) := by
  induction L with
  | nil => exact hf
  | cons j L ih =>
    have z : (j:ℚ) ≤ 16 := by exact_mod_cast ok j (by simp)
    have e := ih (fun a v => ok a (List.mem_cons_of_mem j v))
    intro r
    rw [laterCost,laterCost]
    exact add_le_add (mul_le_mul_of_nonneg_left (e _) (by linarith))
      (mul_le_mul_of_nonneg_left (e _) (by positivity))

theorem laterPerm (f : ℕ → ℚ) {L M : List ℕ} (h : L.Perm M) (r : ℕ) :
    laterCost f L r = laterCost f M r := by
  induction h generalizing r with
  | nil => rfl
  | cons j p ih => rw [laterCost,laterCost,ih,ih]
  | swap j k L => simp only [laterCost];ring
  | trans p q h i => rw [h,i]

theorem laterRaise {f : ℕ → ℚ} (hf : rises f) {L M : List ℕ} {a b : ℕ}
    (ok : validRates M) (y : a≤b) (z : a≤16)
    (v : ∀ r,laterCost f L r ≤ laterCost f M r) (r : ℕ) :
    laterCost f (a::L) r ≤ laterCost f (b::M) r := by
  have h := laterRises hf ok r
  have m : (a:ℚ)≤16 := by exact_mod_cast z
  have t : (a:ℚ)≤b := by exact_mod_cast y
  rw [laterCost,laterCost]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (v r) (show 0 ≤ 1-6*(a:ℚ)/2048 by linarith))
    (mul_le_mul_of_nonneg_left (v (r+1)) (show 0 ≤ 6*(a:ℚ)/2048 by positivity)))
  nlinarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr h)]

theorem upperExtra {f : ℕ → ℚ} (hf : rises f) {M : List ℕ}
    (ok : validRates M) (b r : ℕ) :
    laterCost f M r ≤ laterCost f (b::M) r := by
  have h := laterRises hf ok r
  rw [laterCost]
  nlinarith only [mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr h)]
#print axioms laterRaise
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
