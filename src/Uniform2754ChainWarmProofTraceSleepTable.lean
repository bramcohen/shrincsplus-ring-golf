import Uniform2754ChainWarmProofTraceSleepRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Assignment
open PhysicalSum.ChainRim.Temperature (atRates)
def window (f : ℕ → ℕ) (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => f j :: window f (j+1) n

def slide (v : ℕ) : List ℕ → List ℕ
  | x::y::xs => (2048*x+v*y) :: slide v (y::xs)
  | _ => []

def rounds (v : ℕ) (w : List ℕ) : ℕ → List ℕ
  | 0 => w
  | n+1 => slide v (rounds v w n)

theorem slideEq (f : ℕ → ℕ) (v j n : ℕ) :
    slide v (window f j (n+1)) = window (step v f) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change (step v f j :: slide v (window f (j+1) (n+1))) =
      (step v f j :: window (step v f) (j+1) n)
    rw [ih]

theorem roundsEq (f : ℕ → ℕ) (v j n k : ℕ) :
    rounds v (window f j (n+k)) k = window (advance v f k) j n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [rounds,show n+(k+1)=n+1+k by omega, ih (n+1),slideEq]
    rfl

def tabulate (l m t c j n : ℕ) :=
  rounds 8 (rounds 4 (rounds 1 (window (initial c) j (n+t+m+l)) l) m) t

theorem tabulateEq (l m t c j n : ℕ) :
    tabulate l m t c j n = window (readings l m t c) j n := by
  unfold tabulate readings
  rw [roundsEq, roundsEq, roundsEq]

theorem lookup (l m t c j : ℕ) :
    atRates l m t c j = ((tabulate l m t c j 1).getD 0 0 : ℚ)/denom l m t := by
  rw [readingEq,tabulateEq]
  rfl

#print axioms lookup
