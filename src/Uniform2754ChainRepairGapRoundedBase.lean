import Uniform2754ChainRepairGapGridBase
import Uniform2754ChainRepairGapFixedPoint

/-! The two updates of the base accumulator for each generation of the shared grid. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Uniform2754

def roundedFactor (D : ℕ) (o x : ℚ) (V : ℕ → ℚ) (a i m : ℕ) :=
  GapFixed.up (1 + o*((GapFixed.read (GapFixed.power D (m*2^(a-i-1)))-1)*(1+x*V i)))

def roundedBase (g : ℕ) (D : ℕ) (o x : ℚ) (V : ℕ → ℚ) (a : ℕ) : ℕ → ℕ
  | 0 => GapFixed.unit
  | i+1 =>
    let prev := roundedBase g D o x V a i
    let full := GapFixed.power (roundedFactor D o x V a i 2) (g*2^i-1)
    let ends := GapFixed.power (roundedFactor D o x V a i 1) 2
    GapFixed.mul (GapFixed.mul prev full) ends

variable {D : ℕ} {o x : ℚ} {V : ℕ → ℚ}

private theorem sizeCast (i : ℕ) : size i = ((2^i : ℕ) : ℤ) := by simp [size]

theorem factorBounds (hd : 1 ≤ GapFixed.read D) (ho : 0 ≤ o) (a i m : ℕ) (hx : 0 ≤ 1+x*V i) :
    0 ≤ baseFactor (GapFixed.read D) o x V a i m ∧
    baseFactor (GapFixed.read D) o x V a i m ≤ GapFixed.read (roundedFactor D o x V a i m) := by
  unfold baseFactor roundedFactor
  rw [sizeCast,Int.toNat_natCast]
  constructor
  · exact add_nonneg zero_le_one (mul_nonneg ho
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hd)) hx))
  refine le_trans ?_ (GapFixed.up_le _)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_sub (GapFixed.power_le _ _) le_rfl) hx) ho) _

theorem gridBase_le (g a : ℕ) (hg : 0 < g) (hd : 1 ≤ GapFixed.read D) (ho : 0 ≤ o)
    (hx : ∀ i < a, 0 ≤ 1+x*V i) :
    gridBase g a (GapFixed.read D) o x V ≤ GapFixed.read (roundedBase g D o x V a a) := by
  rw [gridBase_eq _ (by omega)]
  suffices ∀ b ≤ a,
      (∏ i ∈ range b, baseFactor (GapFixed.read D) o x V a i 2 ^ (((g : ℤ)*size i).toNat-1) *
        baseFactor (GapFixed.read D) o x V a i 1 ^ 2) ≤ GapFixed.read (roundedBase g D o x V a b) from
    this a le_rfl
  intro b hb
  induction b with
  | zero => simp [roundedBase,GapFixed.one]
  | succ i ih =>
    have h := factorBounds hd ho a i 2 (hx i hb)
    have e := factorBounds hd ho a i 1 (hx i hb)
    have full := (pow_le_pow_left₀ h.1 h.2 (g*2^i-1)).trans (GapFixed.power_le _ _)
    have ends := (pow_le_pow_left₀ e.1 e.2 2).trans (GapFixed.power_le _ _)
    rw [prod_range_succ,← mul_assoc,roundedBase,
      sizeCast,← Nat.cast_mul,Int.toNat_natCast]
    refine le_trans (mul_le_mul ?_ ends (pow_nonneg e.1 _) (GapFixed.nn _)) (GapFixed.mul_le _ _)
    exact le_trans (mul_le_mul (ih (by omega)) full (pow_nonneg h.1 _) (GapFixed.nn _)) (GapFixed.mul_le _ _)

#print axioms factorBounds
#print axioms gridBase_le
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
