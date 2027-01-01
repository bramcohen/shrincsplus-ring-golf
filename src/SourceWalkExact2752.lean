import SourceWalkGrid2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open Bulk.Capped (grid)
namespace FixedUnit

/-! SourceLean2752.md, Exact forward recurrence with the first unit throughout. -/
variable (i : Fin 3) (q e t : ℕ)

def factor : ℕ → ℕ
  | 0 => 1
  | b+1 => if b = 0 then 1 else factor b * advanceUnit (Event.width i) b q 1

theorem unit_eq (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 7) :
    populationUnit gridUnit i q 1 = factor i q b * populationUnit gridUnit i q b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : b = 0
    · subst b
      rw [factor,if_pos rfl,one_mul]
    rw [factor,if_neg h,mul_assoc,← populationUnit_step _ _ _ b (by omega)]
    exact ih (by omega) (by omega)

theorem rescale (pos : 0 < populationUnit gridUnit i q 1) (b : ℕ)
    (lo : 1 ≤ b) (hi : b ≤ 7) (z : ℕ) :
    (↑(factor i q b * z) : ℚ) / populationUnit gridUnit i q 1 =
      (z : ℚ) / populationUnit gridUnit i q b := by
  have h : factor i q b ≠ 0 := by
    intro he
    rw [unit_eq i q b lo hi,he,zero_mul] at pos
    exact Nat.lt_irrefl _ pos
  rw [unit_eq i q b lo hi,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast h)

def mass : ℕ → Paired.Duty.Numeric.Kernel → ℕ
  | 0, _ => 0
  | b+1, F =>
    if h : 1 ≤ b ∧ b ≤ 6 then
      mass b (ordinaryStep (Event.width i) b q F) +
      factor i q b * ingress grid i q e t ⟨b,by omega⟩ F
    else 0

def table : Table := fun b F => (mass i q e t b F : ℚ) / populationUnit gridUnit i q 1

theorem forward (pos : 0 < populationUnit gridUnit i q 1) :
    ForwardBound grid gridUnit i q e t (table i q e t) := by
  constructor
  · intro F
    unfold table
    positivity
  · intro b lo hi F
    rw [startStep_eq _ _ _ _ _ _ _ hi]
    unfold table
    rw [show mass i q e t (b.val+1) F =
          mass i q e t b.val (ordinaryStep (Event.width i) b.val q F) +
          factor i q b.val * ingress grid i q e t b F by
            rw [mass,dif_pos ⟨lo,hi⟩],
        Nat.cast_add,add_div,rescale i q pos b.val lo (by omega)] <;> exact le_rfl

def total :=
  factor i q 7 * numerator grid gridUnit i q e t 0 +
    mass i q e t 7 (terminal gridUnit i q false)

private theorem atZero (R : ℕ) (i : Fin 3) (q : ℕ) :
    divisor R i q 0 = populationUnit R i q 7 := by rfl

private theorem joinScaled (a b c u v : ℕ)
    (eq : (↑(a*b) : ℚ) / u = (b : ℚ) / v) :
    (b : ℚ) / v + (c : ℚ) / u = (↑(a*b+c) : ℚ) / u := by
  rw [Nat.cast_add, add_div, eq]

theorem total_eq (pos : 0 < populationUnit gridUnit i q 1) :
    charge grid gridUnit i q e t 0 + table i q e t 7 (terminal gridUnit i q false) =
      (total i q e t : ℚ) / populationUnit gridUnit i q 1 := by
  exact joinScaled (factor i q 7) (numerator grid gridUnit i q e t 0)
    (mass i q e t 7 (terminal gridUnit i q false)) (populationUnit gridUnit i q 1)
    (divisor gridUnit i q 0)
    ((rescale i q pos 7 (by decide) (by decide) (numerator grid gridUnit i q e t 0)).trans
      (congrArg (fun v : ℕ => (numerator grid gridUnit i q e t 0 : ℚ) / v)
        (atZero gridUnit i q).symm))

#print axioms atZero
#print axioms joinScaled
#print axioms unit_eq
#print axioms rescale
#print axioms forward
#print axioms total_eq
end FixedUnit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
