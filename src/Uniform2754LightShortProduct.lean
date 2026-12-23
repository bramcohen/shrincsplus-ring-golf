import Uniform2754LightGroupProduct

/-! UNTESTED. Whenever D+s ≤ 12 every active ticket uses the
small side. The coefficient table is then completely independent
of the final split, even at higher loads. -/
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

def shortCoeff (F : ℕ → ℕ → ℕ) (D x i : ℕ) :=
  loop (fun r => raiseTicket (D-x) r
    (F (r+x) (r+i) * (r+i).choose r * (D-x).descFactorial r)) (D-x+1)

theorem coefficient_small (F : Side) (D x i : ℕ) (hd : D ≤ 12) (hx : x ≤ D) :
    coefficient F D x i false false = shortCoeff (F false) D x i ∧
    coefficient F D x i false true = 0 := by
  simp only [coefficient, shortCoeff, loopEq]
  constructor
  · refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    simp [coefficientTerm, show ¬ 12 < r+x by omega]
  · refine sum_eq_zero fun r hr => ?_
    rw [mem_range] at hr
    simp [coefficientTerm, show ¬ 12 < r+x by omega]

def shortProduct (q D j s : ℕ) (C G : ℕ → ℕ → ℕ) :=
  loop (fun x =>
    let e := D-x+s
    raiseTicket (2*q) (D+s+(D-x)) (loop (fun i =>
      if j-i ≤ e then lanePay (C x i) (fun _ => G e (j-i)) else 0)
      (min x j+1))) (D+1)

theorem shortProduct_eq (q D j s : ℕ) (F G : Side) (hd : D+s ≤ q) (small : D+s ≤ 12) :
    shortProduct q D j s (shortCoeff (F false) D) (G false) = contraction q D j s F G := by
  rw [← product_eq q D j s F G hd]
  simp only [groupProduct, shortProduct, loopEq]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  apply congrArg (raiseTicket (2*q) (D+s+(D-x)))
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨left, right⟩ := coefficient_small F D x i (by omega) (by omega)
  simp [show ¬ 12 < D-x+s by omega, left, right, lanePay_eq]

#print axioms shortProduct_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
