import Alias29Local
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Moment AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
structure Block where
 H : Type
 I : Type
 [helpers : Fintype H]
 [samples : Fintype I]
 hq : 0 < Fintype.card H
 μ : Law I
 t : Tapes H
 pre : Prefix μ t
 extra : I → ℚ
 extraPos : ∀ i, 0 ≤ extra i
attribute [instance] Block.helpers Block.samples
namespace Block
def value (p : Block) (f : ℚ → ℚ) := p.μ.ev (fun i => f (p.pre.amount p.extra i))
def direct (p : Block) := ∑ j, p.pre.bound j
def first (p : Block) := ∑ j, p.pre.x j * p.pre.m j
def repair (p : Block) := p.μ.ev p.extra
theorem cap (p : Block) : p.value (fee width) ≤ p.repair + p.direct :=
 p.pre.averaged p.hq p.extra p.extraPos
theorem mean (p : Block) : p.value id ≤ p.repair + p.first := by
 change p.μ.ev (fun i => p.extra i + ∑ j, p.pre.x j * p.pre.g j i) ≤ _
 rw [RootGame.add, interchange p.μ (fun j i => p.pre.x j * p.pre.g j i)]
 apply add_le_add le_rfl
 apply sum_le_sum
 intro j _
 rw [RootGame.mul]
 exact mul_le_mul_of_nonneg_left (p.pre.first j) (p.pre.pos j)
theorem best (p : Block) : p.value (fee width) ≤ p.repair + min p.direct p.first := by
 rw [min_def]
 split
 · exact p.cap
 apply le_trans _ p.mean
 exact RootGame.mono p.μ fun i => by
  have hx : 0 ≤ p.pre.amount p.extra i := add_nonneg (p.extraPos i)
   (sum_nonneg fun j _ => mul_nonneg (p.pre.pos j) (p.pre.obs j i))
  simpa using optimalAt (x:=p.pre.amount p.extra i) (by decide +kernel : 0 < width) hx
end Block
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
structure Mixture (μ : Law I) (x : J → I → ℚ) (B : Type) [Fintype B] where
 b : B → Block
 rate : B → ℚ
 pos : ∀ i, 0 ≤ rate i
 covers : ∀ f : ℚ → ℚ, f 0 = 0 → (∀ v, 0 ≤ v → 0 ≤ f v) →
  (∑ j, μ.ev (fun i => f (x j i))) ≤ ∑ i, rate i * (b i).value f
namespace Mixture
variable {μ : Law I} {x : J → I → ℚ} (d : Mixture μ x B)
def mean (d : Mixture μ x B) := ∑ i, d.rate i * ((d.b i).repair + (d.b i).first)
theorem ordinaryMean : μ.ev (sumAt x) ≤ d.mean := by
 unfold sumAt
 rw [interchange μ x]
 apply (d.covers id rfl (fun _ h => h)).trans
 exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (d.b i).mean (d.pos i)
end Mixture
open CellChoice.Prefix
end
end Short2755.Primary.RootGame.Alias29
