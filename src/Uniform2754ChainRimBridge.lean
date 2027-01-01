import Uniform2754OrdinaryHistoryProbeOwnerFlat
import Uniform2754RimArithmeticEndExact78Share2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Pool Signed Reentry.Uniform2754.HighSource.Rolling RimArithmetic
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def read : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, i+1 => read xs i

def delta : List ℤ → List ℤ
  | [] => []
  | x::xs => (read xs 0 - 256*x) :: delta xs

theorem step (x : List ℤ) (i : ℕ) :
    read (delta x) i = read x (i+1) - 256*read x i := by
  induction x generalizing i with
  | nil => simp [delta,read]
  | cons x xs ih => cases i <;> simp [delta,read,ih]

def power : ℕ → List ℤ → List ℤ
  | 0,x => x
  | n+1,x => delta (power n x)

theorem baseRead (x : List ℕ) (i : ℕ) : read (x.map Int.ofNat) i = (Reentry.Uniform2754.HighSource.Rolling.get x i : ℤ) := by
  induction x generalizing i with
  | nil => simp [read,Reentry.Uniform2754.HighSource.Rolling.get]
  | cons x xs ih => cases i <;> simp [read,Reentry.Uniform2754.HighSource.Rolling.get,ih]

theorem scaled (x : List ℤ) (f : ℕ → ℚ) (n i : ℕ)
    (eq : ∀ j, i ≤ j → j ≤ i+n → f j = (read x j : ℚ) / denominator j) :
    mix (List.replicate n ((0:ℚ)-256,(256:ℚ))) f i =
      (read (power n x) i : ℚ) / denominator i := by
  induction n generalizing i with
  | zero => exact eq i le_rfl le_rfl
  | succ n ih =>
    rw [List.replicate_succ,mix,ih i (fun j a b => eq j a (by omega)),
      ih (i+1) (fun j a b => eq j (by omega) (by omega)),power,step]
    rw [show denominator (i+1) = denominator i * 256 by simp [denominator,pow_succ,mul_assoc]]
    push_cast
    ring

def nums (c i : ℕ) :=
  (read (power i ((lookup candidate78 c).map Int.ofNat)) 0).toNat

noncomputable def price (c i : ℕ) : ℚ :=
  if 6 ≤ c then pulse0 i else (nums c i : ℚ) / denominator 0

theorem priceEq (h : ∀ c j, c < 6 → c+j ≤ 28 →
    RimArithmetic.numerator c j = (Reentry.Uniform2754.HighSource.Rolling.get (lookup candidate78 c) j : ℤ)) (c i : ℕ) (hi : c+i ≤ 28) :
    rateTable c i = price c i := by
  unfold rateTable price
  by_cases hc : 6 ≤ c
  · simp [hc]
  rw [if_neg hc, if_neg hc, positiveParts, inverse, Pool.transform,
    scaled ((lookup candidate78 c).map Int.ofNat)]
  · unfold nums
    generalize read _ _ = a
    have d : (0 : ℚ) < denominator 0 := by unfold denominator; positivity
    by_cases ha : 0 ≤ a
    · rw [max_eq_right (div_nonneg (by exact_mod_cast ha) d.le)]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg ha).symm
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge ha) d.le),
        Int.toNat_of_nonpos (le_of_not_ge ha)]
      simp
  intro j _ hj
  rw [RimArithmetic.transfer,h c j (by omega) (by omega),baseRead]

#print axioms priceEq
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
