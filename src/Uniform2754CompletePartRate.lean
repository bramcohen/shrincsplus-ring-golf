import Uniform2754CompletePrefix
import Uniform2754CompletePieces
import Uniform2754CompleteContraction

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
open Finset Contacts Batch
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

/-- Fix a cut after the last possible appointment. W includes the prefix
moment, the marker polynomial and the target residue surcharge. -/
structure Cut (j : ℕ) where
  s : ℕ
  late : j+1+10 ≤ s
  hi : s ≤ 36
  block : s%4 = 0
  W : ℕ → ℚ
  nn : ∀ r, 0 ≤ W r

variable {j n : ℕ} (C : Cut j)

def Cut.L : ℕ := 2^(min (C.s-(j+1)) 11)

def Cut.raw (n d : ℕ) : ℚ :=
  ∑ r ∈ range (d+1), C.W r * contraction n r C.L (fun h =>
    (fullPrice n (n+1) (Wave.Complete.packed (n+1)) (2^512) (2^576) (2^256) C.s h : ℚ) /
      (↑(2^512 : ℕ) : ℚ))

def Cut.price (G : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) : ℚ :=
  ∑ r ∈ range (d+1), C.W r *
    ((numerator n r C.L (G n C.s) : ℚ) / ((↑(2^512 : ℕ) : ℚ) * (C.L : ℚ)^n))

variable {G : ℕ → ℕ → ℕ → ℕ}

theorem Cut.bound (cap : DegreeCap G) (lo : 5 ≤ n) (hi : n ≤ 28) (d : ℕ) :
    C.raw n d ≤ C.price G n d := by
  unfold raw price
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (C.nn r)
  refine contraction_bound _ _ _ _ _ _ (by unfold L; positivity) (by positivity) ?_
  intro h hh
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (cap n C.s h lo hi (by have := C.late; omega) C.hi C.block hh)

variable {k : Fin 3} {m : Fin 8}

/-- Choose the cheaper valid route separately for each owner census.
Both alternatives charge the event before applying the common load price. -/
inductive PieceRate (G : ℕ → ℕ → ℕ → ℕ) (j n : ℕ) (k : Fin 3) (p : ℕ × ℕ) (v : ℚ) : Prop where
  | cut (A : Cut j) (physical : occurrenceCost (part j p) k n ≤ A.raw n p.1)
      (numeric : A.price G n p.1 ≤ v)
  | guardOnly (physical : occurrenceCost (part j p) k n ≤ v)

theorem sumRates (cap : DegreeCap G) (lo : 5 ≤ n) (hi : n ≤ 28)
    (hj : interior j) (v : ℕ × ℕ → ℚ)
    (rates : ∀ p ∈ pieces n m, PieceRate G j n k p (v p)) :
    occurrenceCost (Sizes.group j m) k n ≤ ∑ p ∈ pieces n m, v p := by
  refine (addParts hj).trans (sum_le_sum fun p hp => ?_)
  cases rates p hp with
  | cut A phys num => exact phys.trans ((A.bound cap lo hi p.1).trans num)
  | guardOnly phys => exact phys

#print axioms sumRates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
