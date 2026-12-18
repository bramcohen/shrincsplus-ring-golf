import Alias29ColumnClose
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def cost (x : ℚ) (q : ℕ) := floorQ*q+(1-(1-(x-floorQ))^q)
theorem bounds {x : ℚ} (l : floorQ ≤ x) (h : x ≤ 1) (q : ℕ) :
    0 ≤ cost x q ∧ cost x q ≤ q*x := by
  have p : 0 ≤ floorQ := by decide +kernel
  have v := PrefixMean.bounds (sub_nonneg.mpr l) (show x-floorQ ≤ 1 by linarith) q
  unfold cost
  constructor
  · exact add_nonneg (mul_nonneg p (Nat.cast_nonneg _))
      (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
  · unfold PrefixMean.seen at v
    linarith only [v.2.1]

variable {K Msg D : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (g : K → Game D) (adv : K → Adv Salt Msg D) (q L : ℕ) (w : Row)
def charge (u : Game D) (a : Adv Salt Msg D) (q L : ℕ) (w : Row)
    (i : (sample u a q L w).I) :=
  let z := (sample u a q L w).out i
  cost (price u (z.1++z.2.1)) q + leave u.covered q w.cap z.1 z.2.1 z.2.2.core.early.length

def permitted (q L : ℕ) := L = 2^40 ∨ (L = q ∧ q ≤ 2^40)
def posted (u : Game D) (a : Adv Salt Msg D) (q : ℕ) : ℝ≥0∞ :=
  ⨅ L, ⨅ _ : permitted q L, ⨅ w : Row,
    ENNReal.ofReal ((sample u a q L w).law.ev (charge u a q L w):ℝ)
theorem posted_le (u : Game D) (a : Adv Salt Msg D) (h : permitted q L) :
    posted u a q ≤ ENNReal.ofReal ((sample u a q L w).law.ev (charge u a q L w):ℝ) := by
  exact iInf_le_of_le L (iInf_le_of_le h (iInf_le _ w))

def splitRisk :=
  ∑ k, ENNReal.ofReal (ν.wt k:ℝ) * posted (g k) (adv k) q
def splitBill := (law ν g adv q L w).ev (fun i => charge (g i.1) (adv i.1) q L w i.2)
local notation "t" => trial ν g adv q L w
theorem split_trial :
    splitBill ν g adv q L w ≤ (t).tape.cost q + (t).tape.ev (terminalCost (t).count.n w (t).earlyScore) := by
  unfold Tape.cost
  rw [←RootGame.add]
  exact le_rfl

theorem split_le (h : permitted q L) :
    splitRisk ν g adv q ≤ ENNReal.ofReal (splitBill ν g adv q L w:ℝ) := by
  rw [splitBill,law,jointLaw.ev,Law.ev,Rat.cast_sum]
  have nn (k : K) : 0 ≤ (sample (g k) (adv k) q L w).law.ev (charge (g k) (adv k) q L w) := by
    refine sum_nonneg fun i _ => mul_nonneg ((sample (g k) (adv k) q L w).law.pos i) ?_
    let z := (sample (g k) (adv k) q L w).out i
    have b := rates (g k) (z.1++z.2.1)
    exact add_nonneg (bounds b.1 b.2.1 q).1 (leaveNN _ _ _ _ _ _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Rat.cast_nonneg.mpr (mul_nonneg (ν.pos k) (nn k)))]
  apply sum_le_sum
  intro k _
  rw [Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (ν.pos k))]
  exact mul_le_mul' le_rfl (posted_le q L w _ _ h)
#print axioms split_le
#print axioms split_trial
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
