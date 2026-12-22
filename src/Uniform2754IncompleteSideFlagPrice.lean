import Uniform2754IncompleteSideFlagPay
namespace Uniform2754.SideEval.Wide.Four.Spec
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
noncomputable section

def price (s : Spec) : ℚ := (s.p:ℚ)/1000
def plain (s : Spec) (b y : ℕ) := s.price + (s.unitsAt b y:ℚ)/2048

def priorFee (b : ℕ) : ℚ :=
  let d := min (b/2) (1024-b/2)
  if (decode b).1 = 10 ∧ d < 512 then
    1/((max 24 (2^(1+Nat.log2 (2*d+1))) : ℕ):ℚ)
  else 0

def extra (s : Spec) (b y : ℕ) :=
  priorFee b * (1 + (s.unitsAt b y:ℚ)/2048 / s.price)

variable {s : Spec} {b v y i : ℕ}

theorem positive (g : s.Valid) : 0 < s.price := by
  have h : 0 < s.p := lt_of_lt_of_le (by decide) g.price
  unfold price
  positivity

theorem plainBound (s : Spec) (b y : ℕ) :
    2^23 * s.plain b y ≤ (s.coefficient b y:ℚ) := by
  have le : s.p*2^23 ≤ 1000*s.fixed := by unfold fixed; omega
  have h : (s.p:ℚ)*2^23 ≤ 1000*(s.fixed:ℚ) := by exact_mod_cast le
  unfold plain price coefficient
  push_cast
  linarith

theorem multiplierBound (g : s.Valid) (b : ℕ) :
    2^17 * priorFee b ≤ s.multiplier b * s.price := by
  unfold priorFee multiplier
  dsimp only
  split
  · let t := max 24 (2^(1+Nat.log2 (2*min (b/2) (1024-b/2)+1)) : ℕ)
    have ht : 0 < t := lt_of_lt_of_le (by decide) (le_max_left 24 _)
    have hp : 0 < s.p := lt_of_lt_of_le (by decide) g.price
    let a := (1000*2^17+s.p*t-1)/(s.p*t)
    have le : 1000*2^17 ≤ a*(s.p*t) := by
      have pos := Nat.mul_pos hp ht
      have rem := Nat.mod_lt (1000*2^17+s.p*t-1) pos
      have e := Nat.mod_add_div (1000*2^17+s.p*t-1) (s.p*t)
      rw [Nat.mul_comm a]
      unfold a
      omega
    have h : (1000:ℚ)*2^17 ≤ (a:ℚ)*((s.p:ℚ)*t) := by exact_mod_cast le
    change 2^17*(1/(t:ℚ)) ≤ (a:ℚ)*((s.p:ℚ)/1000)
    field_simp
    linarith
  simp

theorem extraBound (g : s.Valid) (b y : ℕ) :
    2^40 * s.extra b y ≤ (s.multiplier b:ℚ) * s.coefficient b y := by
  have pos := positive g
  have nn : 0 ≤ s.plain b y := add_nonneg pos.le (by positivity)
  apply le_of_mul_le_mul_right _ pos
  have h := mul_le_mul (multiplierBound g b) (plainBound s b y)
    (mul_nonneg (by norm_num) nn) (mul_nonneg (Nat.cast_nonneg _) pos.le)
  calc
    _ = (2^17 * priorFee b) * (2^23 * s.plain b y) := by
      unfold extra plain
      field_simp
    _ ≤ _ := h.trans_eq (by ring)

theorem rationalPrice (g : s.Valid) (hb : 0 < b) (hi : b ≤ y) (hy : y ≤ s.last)
    (hj : i < 4) (ok : s.batch.fits b v = true) (age : s.age ≤ (decode b).1) :
    s.plain b y * digit 128 ((y-b)*4+i) v +
      s.extra b y * previous v y b (direction b) i ≤
        (digit 128 ((y-b)*4+i) (s.cost b v) : ℚ) := by
  have h : (2:ℚ)^17 * (s.coefficient b y * (digit 128 ((y-b)*4+i) v : ℚ)) +
      s.multiplier b * (s.coefficient b y * (previous v y b (direction b) i : ℚ)) ≤
        (digit 128 ((y-b)*4+i) (s.cost b v) : ℚ) * 2^40 := by
    exact_mod_cast coversPrice g hb hi hy hj ok age
  have f := mul_le_mul_of_nonneg_right (plainBound s b y)
    (Nat.cast_nonneg (α := ℚ) (digit 128 ((y-b)*4+i) v))
  have a := mul_le_mul_of_nonneg_right (extraBound g b y)
    (Nat.cast_nonneg (α := ℚ) (previous v y b (direction b) i))
  linarith only [h,f,a]

#print axioms rationalPrice
end
end Uniform2754.SideEval.Wide.Four.Spec
