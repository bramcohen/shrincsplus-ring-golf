import Uniform2754ChainWarmProofInteger
import Uniform2754SmallWide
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

open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
namespace Dot

def packet (q : ℕ) (L I F : ℕ → ℕ → ℕ) : ℕ[X] :=
  ∑ d ∈ range (q+1), ∑ h ∈ range (d+1),
    C (raiseTicket q d (F d h) * L d h) * Polynomial.X ^ I d h

def pack (q : ℕ) (L I F : ℕ → ℕ → ℕ) (r : ℕ) :=
  loop (fun d => loop (fun h => raiseTicket q d (F d h) * L d h * r ^ I d h) (d+1)) (q+1)

theorem packEq (q : ℕ) (L I F : ℕ → ℕ → ℕ) (r : ℕ) :
    (packet q L I F).eval r = pack q L I F r := by
  simp only [packet,pack,loopEq,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem packetEq (q : ℕ) (L I R J F G : ℕ → ℕ → ℕ) (i : ℕ) :
    (packet q L I F * packet q R J G).coeff i = integerCell q L I R J F G i := by
  simp only [packet,integerCell,loopEq,sum_mul]
  simp only [mul_sum,finsetSum_coeff]
  iterate 4
    apply sum_congr rfl
    intro a _
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add,coeff_C_mul_X_pow]

/-- A third factor puts an entire weighted sum in a single digit. The queried
    positions need not be distinct. -/
def weights {α : Type} (S : Finset α) (D : ℕ) (i k : α → ℕ) : ℕ[X] :=
  ∑ a ∈ S, C (k a) * Polynomial.X ^ (D-i a)

def weightWord {α : Type} (S : Finset α) (D : ℕ) (i k : α → ℕ) (r : ℕ) :=
  ∑ a ∈ S,k a * r ^ (D-i a)

theorem weightsEq {α : Type} (S : Finset α) (D : ℕ) (i k : α → ℕ) (r : ℕ) :
    (weights S D i k).eval r = weightWord S D i k r := by
  simp only [weights,weightWord,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem extract {α : Type} (S : Finset α) (D : ℕ) (i k : α → ℕ)
    (ok : ∀ a ∈ S, i a ≤ D) (P : ℕ[X]) :
    (weights S D i k * P).coeff D = ∑ a ∈ S,k a * P.coeff (i a) := by
  simp only [weights,sum_mul,finsetSum_coeff]
  apply sum_congr rfl
  intro a ha
  have h : D = i a + (D - i a) := by have t := ok a ha; omega
  rw [mul_right_comm]
  conv_lhs => arg 2; rw [h]
  rw [coeff_mul_X_pow,coeff_C_mul]

theorem read {α : Type} (S : Finset α) (D : ℕ) (i k : α → ℕ)
    (ok : ∀ a ∈ S, i a ≤ D) (q : ℕ) (L I R J F G : ℕ → ℕ → ℕ) (B : ℕ)
    (fit : weightWord S D i k 1 * (pack q L I F 1 * pack q R J G 1) < B) :
    ∑ a ∈ S, k a * integerCell q L I R J F G (i a) =
      limb B (weightWord S D i k B * (pack q L I F B * pack q R J G B)) D := by
  rw [←weightsEq,←packEq,←packEq,←eval_mul,←eval_mul] at fit ⊢
  rw [polynomial_limb _ _ fit,extract _ _ _ _ ok]
  simp only [packetEq]

#print axioms read
