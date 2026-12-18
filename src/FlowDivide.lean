import FlowWeights
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem extNat {x y : ℕ} (h : ∀ i, i ≤ x ↔ i ≤ y) : x = y :=
  le_antisymm ((h x).mp le_rfl) ((h y).mpr le_rfl)

theorem exactDown (x y s : ℕ) (h : 0 < y) :
    directed s true ((x:ℚ)/y) = down y x s := by
  have hy : (0:ℚ)<y := by exact_mod_cast h
  change ⌊(x:ℚ)/y*s⌋₊ = x*s/y
  rw [div_mul_eq_mul_div]
  apply extNat
  intro i
  rw [Nat.le_floor_iff (by positivity),Nat.le_div_iff_mul_le h,le_div_iff₀ hy]
  norm_cast

theorem exactUp (x y s : ℕ) (h : 0 < y) :
    directed s false ((x:ℚ)/y) = up y x s := by
  have hy : (0:ℚ)<y := by exact_mod_cast h
  change ⌈(x:ℚ)/y*s⌉₊ = (x*s+y-1)/y
  rw [div_mul_eq_mul_div]
  apply extNat
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_le_iff,Nat.lt_ceil,lt_div_iff₀ hy,Nat.le_div_iff_mul_le h,Nat.succ_mul]
    norm_cast
    omega

def integerWeight (e : ℕ) (x : ℤ) := ((2:ℤ)^e*x).toNat

theorem clearDirected (s e : ℕ) (x y : ℤ) (hy : 0 < y) (hx : 0 ≤ x) (b : Bool) :
    directed s b (2^e*(x:ℚ)/y) =
    (if b then down else up) y.toNat (integerWeight e x) s := by
  have a : (integerWeight e x : ℚ) = 2^e*(x:ℚ) := by
    unfold integerWeight
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by positivity)]
    push_cast
    rfl
  have c : (y.toNat : ℚ) = (y:ℚ) := by rw [←Int.cast_natCast,Int.toNat_of_nonneg hy.le]
  rw [←a,←c]
  cases b
  · exact exactUp _ _ _ (by omega)
  · exact exactDown _ _ _ (by omega)

#print axioms clearDirected
end
end Short2755.Primary.Trio.Track.Block.Flow
