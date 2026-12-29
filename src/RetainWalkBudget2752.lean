import RetainForwardUnit2752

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

open Windows

def widthDen : ℕ :=
  4233566932182983561830534051091732347198977301038435044941933865368420008067072

def widthAtom (i : Fin 3) : ℕ :=
  13259844660446897677660399132889935970306396484375 *
    (if i.val = 0 then 223142400 else if i.val = 1 then 86906880 else 2649600)

theorem widthConstant (i : Fin 3) :
    (npos i : ℚ) * Load.unitCap i * 10^6 / 2^200 =
      (widthAtom i : ℚ) / (widthDen : ℚ) := by
  fin_cases i <;> decide +kernel

def widthTotal (t : Fin 28) (i : Fin 3) (m : ℕ) :=
  widthAtom i * Load.pooled i.val (t.val+1) * m

theorem widthCost (i : Fin 3) (t : Fin 28) (m U : ℕ) :
    Load.commonPrice i t * (Load.unitCap i * ((m : ℚ) / U)) * 10^6 =
      (widthTotal t i m : ℚ) / ((widthDen * U : ℕ) : ℚ) := by
  calc
    _ = ((npos i : ℚ) * Load.unitCap i * 10^6 / 2^200) *
        (Load.pooled i.val (t.val+1) : ℚ) * ((m : ℚ) / U) := by
      unfold Load.commonPrice Load.common
      ring
    _ = _ := by
      rw [widthConstant]
      simp only [widthTotal, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
      ring

def walkUnit (q : ℕ) := 2^192 * rowUnit gridUnit q

def walkMass (D : Books) (S : Thresholds) (t : Fin 28) (i : Fin 3)
    (B : Populations) :=
  numerator D gridUnit i (t.val+1) (S i t).1 (S i t).2 0 +
    B 7 (terminal gridUnit i (t.val+1) false)

private theorem divisor_last (R : ℕ) (i : Fin 3) (q : ℕ) :
    divisor R i q 0 = 2^192 * rowUnit R q := by
  unfold divisor
  apply congrArg (fun n : ℕ => 2^192 * n)
  rw [deckUnit, if_pos (by rfl)]

private theorem population_last (R : ℕ) (i : Fin 3) (q : ℕ) :
    populationUnit R i q 7 = 2^192 * rowUnit R q := by
  unfold populationUnit
  apply congrArg (fun n : ℕ => 2^192 * n)
  change rollUnit (Event.width i) q (rowUnit R q) 0 = _
  rw [rollUnit]

private theorem joinMass (x y a b u : ℕ) (ha : a = u) (hb : b = u) :
    (x : ℚ) / a + (y : ℚ) / b = ((x+y : ℕ) : ℚ) / u := by
  rw [ha, hb, Nat.cast_add, add_div]

theorem massPrice (D : Books) (S : Thresholds) (t : Fin 28) (i : Fin 3)
    (B : Populations) :
    charge D gridUnit i (t.val+1) (S i t).1 (S i t).2 0 +
      scaledTable gridUnit i (t.val+1) B 7 (terminal gridUnit i (t.val+1) false) =
        (walkMass D S t i B : ℚ) / (walkUnit (t.val+1) : ℚ) := by
  exact joinMass (numerator D gridUnit i (t.val+1) (S i t).1 (S i t).2 0)
    (B 7 (terminal gridUnit i (t.val+1) false))
    (divisor gridUnit i (t.val+1) 0) (populationUnit gridUnit i (t.val+1) 7)
    (walkUnit (t.val+1)) (divisor_last gridUnit i _) (population_last gridUnit i _)

theorem widthTotal_mono (t : Fin 28) (i : Fin 3) {m n : ℕ} (h : m ≤ n) :
    (widthTotal t i m : ℚ) ≤ (widthTotal t i n : ℚ) :=
  Nat.cast_le.mpr (Nat.mul_le_mul_left (widthAtom i * Load.pooled i.val (t.val+1)) h)

private theorem cast_budget (M : Fin 3 → ℕ) (ticks U : ℕ) (hU : 0 < U)
    (h : (∑ i, M i) * 10^9 ≤ ticks * U) :
    (∑ i, (M i : ℚ)) / (U : ℚ) ≤ (ticks : ℚ) / 10^9 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h

theorem walkBudget (D : Books) (S : Thresholds) (t : Fin 28) (ht : 2 < t.val+1)
    (B : Fin 3 → Populations) (M : Fin 3 → ℕ) (ticks : ℕ)
    (ok : ∀ i, ForwardBound D gridUnit i (t.val+1) (S i t).1 (S i t).2
      (scaledTable gridUnit i (t.val+1) (B i)))
    (bound : ∀ i, walkMass D S t i (B i) ≤ M i)
    (hU : 0 < walkUnit (t.val+1))
    (budget : (∑ i, widthTotal t i (M i)) * 10^9 ≤
      ticks * (widthDen * walkUnit (t.val+1))) :
    (∑ p ∈ range 8, subtotal D S t p) ≤ (ticks : ℚ) / 10^9 := by
  refine (forwardSubtotal D S t ht _ ok).trans ?_
  rw [sum_mul]
  have hd : 0 < widthDen := by unfold widthDen; positivity
  have hu : 0 < ((widthDen * walkUnit (t.val+1) : ℕ) : ℚ) := by positivity
  apply le_trans (b := (∑ i, (widthTotal t i (M i) : ℚ)) /
    ((widthDen * walkUnit (t.val+1) : ℕ) : ℚ))
  · rw [Finset.sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [massPrice, widthCost]
    exact div_le_div_of_nonneg_right (widthTotal_mono t i (bound i)) hu.le
  · exact cast_budget (fun i => widthTotal t i (M i)) ticks _ (Nat.mul_pos hd hU) budget

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
