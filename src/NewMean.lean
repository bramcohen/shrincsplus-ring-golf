import PrepaidD
import RepairTerminal
import Join
namespace Short2755.Primary.Headroom
open Windows Credit Pooled Exit Continuation
set_option exponentiation.threshold 100000
set_option maxHeartbeats 90000000
set_option maxRecDepth 100000
def rows : List (ℕ × ℕ × ℕ) := [
  (10,627295647898229354661,0),
  (11,1208140270098510591935,0),
  (12,2241052517403998792309,0),
  (13,4024834117898430463489,0),
  (14,7027505236118840261818,0),
  (15,11969058890005386959599,2154252550663011136466),
  (16,19939418902109776971884,3536860793927799231741),
  (17,32564619167780609213213,5698015337614728420537),
  (18,52238667035930797402914,9024052823196957791888),
  (19,82443831184680081664738,14070925619720578482120),
  (20,128189646834162373665440,21630335129190736114331),
  (21,196608639625771304444919,32818784824015616810951),
  (22,297760817000191994418476,49196766063647211500640),
  (23,445709788876860550190980,72927181428404457218129),
  (24,659955206984616117216573,106984811253820397639529),
  (25,967327713166695864695659,155432340956013966155062),
  (26,1404480872286755735733344,223782997316448625956791),
  (27,2021154157218353851098957,319478316376587796901142)]
def factor : ℚ := 38923/10000

def directCost (w : Row) : ℚ :=
  ((splitWeights w).zipWith (fun v r =>
    v.1 * relative 0 r.1 r.2.1 + v.2 * relative 1 r.1 r.2.2) rows).sum / 10^12
def priced (w : Row) := directCost w + RepairsJoint.increment w + RepairHist.endCost w

theorem ordered : rows.map Prod.fst = Continuation.counts.map Prod.fst := by decide +kernel
theorem caps (w : Row) (hw : w ∈ tightTable) :
    directCost w < Continuation.total w ∧
    priced w ≤ factor * selectM w ∧
    priced w + 9 * RepairsJoint.increment w < 6 * selectM w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem mean {w : Row} (hw : w ∈ tightTable) {price rest : ℚ}
    (bound : price ≤ (part false w).m + priced w + rest)
    (room : rest ≤ (6-factor)*selectM w) :
    price ≤ (part false w).m + 6*selectM w := by
  linarith only [bound,room,(caps w hw).2.1]

#print axioms caps
#print axioms mean
end Short2755.Primary.Headroom
