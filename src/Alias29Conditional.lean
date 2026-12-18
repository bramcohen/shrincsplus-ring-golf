import Alias29Local
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Moment AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000

/-- A location can mix different numbers of helpers and arbitrary
distributions on the guard data after a prefix. -/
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
/-- Only nonnegative test functions vanishing on an empty location are needed.
The mixture weights may be upwards bounds. -/
structure Mixture (μ : Law I) (x : J → I → ℚ) (B : Type) [Fintype B] where
  b : B → Block
  rate : B → ℚ
  pos : ∀ i, 0 ≤ rate i
  covers : ∀ f : ℚ → ℚ, f 0 = 0 → (∀ v, 0 ≤ v → 0 ≤ f v) →
    (∑ j, μ.ev (fun i => f (x j i))) ≤ ∑ i, rate i * (b i).value f

namespace Mixture
variable {μ : Law I} {x : J → I → ℚ} (d : Mixture μ x B)
def forecast (d : Mixture μ x B) := ∑ i, d.rate i * ((d.b i).repair + min (d.b i).direct (d.b i).first)
def mean (d : Mixture μ x B) := ∑ i, d.rate i * ((d.b i).repair + (d.b i).first)
theorem ordinary : μ.ev (bill width x) ≤ d.forecast := by
  have hw : 0 < width := by decide +kernel
  unfold Moment.bill
  rw [interchange μ (fun j i => fee width (x j i))]
  apply (d.covers (fee width) (by simp [fee, cut,min_eq_left (by positivity : (0:ℚ) ≤ 2*width)]) (fun _ _ => Moment.nonneg hw _)).trans
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (d.b i).best (d.pos i)

theorem ordinaryMean : μ.ev (sumAt x) ≤ d.mean := by
  unfold sumAt
  rw [interchange μ x]
  apply (d.covers id rfl (fun _ h => h)).trans
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (d.b i).mean (d.pos i)
end Mixture
open CellChoice.Prefix
theorem fromMixture [DecidableEq J]
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : J → I → ℚ) {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (nn : ∀ j i, 0 ≤ x j i) (mix : Mixture t.tape.toLaw x B)
    (mean : mix.mean ≤ r*40000/10^6)
    (joint : pairs t.tape.toLaw (lit width x) ≤ (1+1/10^6)*(t.tape.ev (sumAt (lit width x)))^2)
    (other : I → ℚ) (z : ℚ)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : mix.forecast + z ≤ r*a/10^6)
    (heavy : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  exact funded t h low edge x total hd nn (mix.ordinaryMean.trans mean) joint other z point
    ((add_le_add_left mix.ordinary z).trans regular) heavy he p pay
#print axioms fromMixture
end
end Short2755.Primary.RootGame.Alias29
