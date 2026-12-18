import Alias29Tree
import Alias29Fund

namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

/-- A population supplies these data at each sampled location. No
positivity or detailed coverage facts about the rank grid are built in. -/
structure Account (O S : Type) [Fintype O] (mass : ℚ) where
  count : S → ℕ
  child : S → Bool → S
  root : O → S
  load : ℕ
  initial : ∑ j, count (root j) ≤ load
  kept : O × (Fin 44 → Bool) → ℚ
  empty : ∀ j, share count child root load 44 j = 0 → kept j = 0
  subset : ∑ j, kept j ≤ mass
  reciprocal : O × (Fin 44 → Bool) → ℚ
  covers : ∀ j, 1 / share count child root load 44 j ≤ reciprocal j

variable {O S : Type} [Fintype O] {v : ℚ}
def Account.cost (a : Account O S v) :=
  v - ∑ j, a.kept j + ∑ j, (a.kept j)^2 * a.reciprocal j / (4*width)

theorem Account.dominates (a : Account O S v) : fee width v ≤ a.cost := by
  have hb : 0 < width := by decide +kernel
  apply (treeFee a.count a.child hb a.root a.load 44 a.initial a.kept a.kept v a.empty a.subset).trans
  unfold Account.cost
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  rw [sub_self, zero_add, div_eq_mul_one_div ((a.kept j)^2)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.covers j) (sq_nonneg _)) (by positivity)

/-- All sums include the repair remainder inside v. -/
theorem regularBound {I J : Type} [Fintype I] [Fintype J]
    (μ : Law I) (x : J → I → ℚ) (a : ∀ j i, Account O S (x j i)) :
    μ.ev (bill width x) ≤ ∑ j, μ.ev (fun i => (a j i).cost) := by
  rw [←interchange μ (fun j i => (a j i).cost)]
  exact RootGame.mono μ (fun i => sum_le_sum fun j _ => (a j i).dominates)

theorem jointFunded {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : J → I → ℚ) {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (nn : ∀ j i, 0 ≤ x j i) (mean : t.tape.ev (sumAt x) ≤ r*40000/10^6)
    (joint : pairs t.tape.toLaw (lit width x) ≤ (1+1/10^6)*(t.tape.ev (sumAt (lit width x)))^2)
    (other : I → ℚ) (z : ℚ)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (data : ∀ j i, Account O S (x j i))
    (regular : (∑ j, t.tape.ev (fun i => (data j i).cost)) + z ≤ r*a/10^6)
    (heavy : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  apply funded t h low edge x total hd nn mean joint other z point _ heavy he p pay
  exact (add_le_add_left (regularBound t.tape.toLaw x data) z).trans regular
#print axioms jointFunded
end
end Short2755.Primary.RootGame.Alias29
