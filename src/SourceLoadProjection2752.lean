import SourcePriceStep2752

/-! SourceLoadProjection2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

open RetainBatch2752 (adaptive adaptive_eq)

private theorem seeds_nat (k : Fin 3) (q : ℕ) (F : Marked → ℕ) :
    value F (fastSeeds k q) = freeNat q q 1 (Event.width k-1)
      (fun i => if i = 0 then 0 else F ⟨⟨i,0,0,0⟩,0,0,0⟩) := by
  rw [fastSeeds,branch_eq,freeNat]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : i = 0
  · simp [h,value]
  · simp [h,fastChoose_eq,deposit_eq]

theorem Projects.seeds {q a : ℕ} {F G : Marked → ℕ}
    (h : Projects 3 q a F G) (hq : q ≤ 28) (k : Fin 3) :
    value F (fastSeeds k 28) =
      Nat.factorial 28 * ((Event.width k - 1)^(28-q) * a) * value G (fastSeeds k q) := by
  rw [seeds_nat,seeds_nat]
  have start : projection q 0 = Nat.factorial 28 := by simp [projection]
  rw [← start]
  apply projection_free hq 0
  intro i _
  rw [Nat.zero_add]
  by_cases hi : i = 0
  · simp [hi]
  · rw [if_neg hi,if_neg hi]
    exact h ⟨⟨i,0,0,0⟩,0,0,0⟩ (by simp [PrefixFit])

private theorem three_value (k : Fin 3) (q : ℕ) (F : Marked → ℕ) :
    value F (sliceThree k q) =
      value (priceStep k (stage 6) q
        (priceStep k (stage 5) q (priceStep k (stage 4) q F))) (fastSeeds k q) := by
  simp only [sliceThree,sliceScatter_eq,adaptive_eq,expand_eq,
    fusedScatter_eq,scatter_eq,priceStep]

theorem three_project (k : Fin 3) (q : ℕ) (hq : q ≤ 28) (F : Marked → ℕ) :
    value (fun s => projection q s.base.size * F s) (sliceThree k 28) =
      Nat.factorial 28 * (Event.width k - 1)^(3*(28-q)) *
        value F (sliceThree k q) := by
  have base : Projects 0 q 1 (fun s => projection q s.base.size * F s) F := by
    intro s _
    rw [Nat.mul_one]
  have h2 := base.step hq (by decide) k (stage 4)
  have h1 := h2.step hq (by decide) k (stage 5)
  have h0 := h1.step hq (by decide) k (stage 6)
  rw [three_value,three_value,h0.seeds hq k]
  have d₂ : (ratio k (stage 4)).2 = Event.width k - 1 := by rfl
  have d₁ : (ratio k (stage 5)).2 = Event.width k - 1 := by rfl
  have d₀ : (ratio k (stage 6)).2 = 1 := by rfl
  rw [d₂,d₁,d₀,one_pow, Nat.mul_one, Nat.one_mul,
    show 3*(28-q) = (28-q)+(28-q)+(28-q) by omega, pow_add, pow_add]
  ac_rfl

#print axioms seeds_nat
#print axioms Projects.seeds
#print axioms three_value
#print axioms three_project
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
