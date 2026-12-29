import Uniform2752LargeSweepMoment

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- The four raw moments from the mean and the next three cumulants. -/
def raw (x b f g : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | 2 => x^2 + b
  | 3 => x^3 + 3*x*b + f
  | 4 => x^4 + 6*x^2*b + 3*b^2 + 4*x*f + g
  | _ => 0

set_option maxHeartbeats 800000 in
theorem raw_update (x b f g r w : ℚ) (k : ℕ) (hk : k ≤ 4) :
    (1-r/2048) * raw x b f g k + r/2048 * raw (x+2048*w) b f g k =
      raw (x+r*w) (b+r*(2048-r)*w^2) (f+r*(2048-r)*(2048-2*r)*w^3)
        (g+r*(2048-r)*(2048^2-6*r*(2048-r))*w^4) k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp only [raw] <;> ring

def powerSum (ws : List ℚ) (k : ℕ) := (ws.map (fun w => w^k)).sum

def cumulant (r : ℚ) (ws : List ℚ) (z : ℚ) (k : ℕ) :=
  raw (z + r*powerSum ws 1) (r*(2048-r)*powerSum ws 2)
    (r*(2048-r)*(2048-2*r)*powerSum ws 3)
    (r*(2048-r)*(2048^2-6*r*(2048-r))*powerSum ws 4) k

/-- The product functional on formal markers. -/
def weighted (r : ℚ) (F : ℚ → ℚ) : List ℚ → ℚ → ℚ
  | [] => F
  | w :: ws => fun z => (1-r/2048) * weighted r F ws z +
      r/2048 * weighted r F ws (z+2048*w)

theorem weighted_raw (r : ℚ) (ws : List ℚ) (z : ℚ) (k : ℕ) (hk : k ≤ 4) :
    weighted r (fun x => x^k) ws z = cumulant r ws z k := by
  induction ws generalizing z with
  | nil =>
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [weighted,cumulant,powerSum,raw]
  | cons w ws ih =>
    simp only [weighted,ih]
    unfold cumulant
    rw [add_right_comm z (2048*w),raw_update _ _ _ _ _ _ k hk]
    simp only [powerSum,List.map_cons,List.sum_cons,pow_one]
    congr 1 <;> ring

#print axioms weighted_raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
