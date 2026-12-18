import Uniform2754ChainWarmProofTraceSleepNat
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

open PhysicalSum.ChainRim.Temperature (sleepers kernel)

def mixAt (t n H c s p y i : ℕ) :=
  Signed.mix (sleepers t (n-(p+s)) (H-i-s)) (PhysicalSum.ChainRim.price c) y

def term (L : List Packet) (p i : ℕ) (v : ℚ) :=
  if i ≤ p ∧ p-i ≤ size L then (coeff L (p-i):ℚ) / 2048^(p-i) * v else 0

theorem termEq (L : List Packet) (p i : ℕ) (v : ℚ) :
    (∑ j ∈ range (size L+1),factor L j * (if i+j=p then v else 0)) = term L p i v := by
  unfold term
  split
  next h =>
    rw [sum_eq_single_of_mem (p-i) (mem_range.mpr (Nat.lt_succ_of_le h.2))]
    · rw [if_pos (Nat.add_sub_of_le h.1),factorEq]
    intro j _ hj
    simp [show i+j≠p by omega]
  next h =>
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    simp [show i+j≠p by omega]

def column (t s R n H c N a h y l p j : ℕ) :=
  ((p.factorial * R.descFactorial s : ℕ):ℚ) *
  ∑ i ∈ range (size (recent a h)+1), (coeff (recent a h) i:ℚ) / 2048^i *
    term (distant N a y l) p i (mixAt t n H c s p j i)

theorem columnEq (t s R n H c N a h y l p j : ℕ) :
    kernel t s R n H c (five N a h y l) p j =
      column t s R n H c N a h y l p j := by
  rw [kernel,splitFive]
  unfold column mixAt
  simp only [termEq]
  simp only [factorEq]

#print axioms columnEq
