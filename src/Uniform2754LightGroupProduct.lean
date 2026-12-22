import Uniform2754LightFrontCoeff

/-! UNTESTED. A fixed front table can serve every column and output
mask. Column zero has a single inner term per size. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

abbrev Coefficients := ℕ → ℕ → Bool → Bool → ℕ

def Agrees (C : Coefficients) (F : Side) (D : ℕ) : Prop :=
  ∀ x ≤ D, ∀ i ≤ x, ∀ wide side, C x i wide side = coefficient F D x i wide side

def groupProduct (q D j s : ℕ) (C : Coefficients) (G : Side) :=
  loop (fun x =>
    let e := D-x+s
    let wide := decide (12 < e)
    raiseTicket (2*q) (D+s+(D-x)) (loop (fun i =>
      if j-i ≤ e then
        lanePay (C x i wide false) (fun _ => G false e (j-i)) +
        lanePay (C x i wide true) (fun _ => G true e (j-i))
      else 0) (min x j+1))) (D+1)

theorem Agrees.product_eq {C : Coefficients} {F : Side} {D : ℕ} (ok : Agrees C F D)
    (q j s : ℕ) (G : Side) (hd : D+s ≤ q) :
    groupProduct q D j s C G = contraction q D j s F G := by
  rw [contraction_triangle]
  simp only [groupProduct, loopEq, raiseTicket, sum_mul]
  refine sum_congr rfl fun x hx => sum_congr rfl fun i hi => ?_
  rw [mem_range] at hx hi
  have same := ok x (by omega) i (by omega)
  have z := pairedRead_eq q D j s x i F G hd
  simp only [raiseTicket] at z
  rw [← z]
  by_cases h : j-i ≤ D-x+s <;> simp only [pairedRead, same, h, if_true, if_false,
    raiseTicket, zero_mul]

theorem product_eq (q D j s : ℕ) (F G : Side) (hd : D+s ≤ q) :
    groupProduct q D j s (coefficient F D) G = contraction q D j s F G :=
  Agrees.product_eq (C := coefficient F D) (F := F) (D := D)
    (fun _ _ _ _ _ _ => rfl) q j s G hd

#print axioms Agrees.product_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
