import Alias29ContactsPairRankRapid
import Alias29ContactsPairRankLite
import Alias29FastValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500
section
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
def factorAt (lo : Bool) (p : ℕ) := if lo then 0 else p
def reserve (m lo : Bool) (b p : ℕ) :=
  if m then if lo then 0 else 128*radix b*(16*radix b+p) else 2
def power (n p : ℕ) := if n=0 then 1 else p^n
theorem powerEq (n p : ℕ) : power n p = p^n := by unfold power;split;subst n;rfl;rfl

variable (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (R : ℕ) (m d : Masks.Mask)

def calcTerm (x y z w : ℕ) :=
  let s := starts u b
  let a := offer0 b v R x y z w
  let c := offer1 b v R x y z w
  let e := offer2 b v R x y z w
  let f := offer3 b v R x y z w
  let low := factorAt (decide (0<s)) a + factorAt (decide (1<s)) c
  let high := factorAt (decide (2<s)) e + factorAt (decide (3<s)) f
  let part := reserve (m 0) (decide (0<s)) b a * (reserve (m 1) (decide (1<s)) b c *
    (reserve (m 2) (decide (2<s)) b e * reserve (m 3) (decide (3<s)) b f))
  let h := roleCount m true
  let l := roleCount m false
  (n true).descFactorial h * (n false).descFactorial l *
    (power k (center b R x y z w) * (power (n true-h) high * power (n false-l) low)) * part

theorem calcTermEq (t : Quad) :
    manualTerm u b k n v t R m = calcTerm u b k n v R m (t 0) (t 1) (t 2) (t 3) := by
  simp only [manualTerm,calcTerm,powerEq,centerEq,bandRateAt,if_true,Bool.false_eq_true,
    if_false,ask,slotRate,offerEq0,offerEq1,offerEq2,offerEq3,reserve,factorAt,decide_eq_true_eq]
  rfl

def calcOrient (x y z w : ℕ) :=
  signAxis (d 0) (decide (x≤cap b)) * (signAxis (d 1) (decide (y≤cap b)) *
    (signAxis (d 2) (decide (z≤cap b)) * signAxis (d 3) (decide (w≤cap b))))
def calcSum :=
  projectTotal b fun x y z w =>
    let a := calcOrient b d x y z w
    if a=0 then 0 else a * calcTerm u b k n v R m x y z w

theorem calcSumEq : rankEval u b k n v R m d = calcSum u b k n v R m d := by
  unfold rankEval calcSum
  apply congrArg (projectTotal b)
  funext x y z w
  let t : Quad := ![x,y,z,w]
  have h : signProduct d (markSlot b t) = calcOrient b d x y z w := by rfl
  change signProduct d (markSlot b t) * (manualTerm u b k n v t R m:ℤ) = _
  rw [h,calcTermEq]
  simp only
  split
  · rename_i z0;rw [z0,zero_mul]
  rfl
#print axioms calcSumEq
end

open Contacts Paths Finset _root_.Alias29
open scoped Classical
theorem projectAllLite (b : ℕ) : FastEnd.projectAll b=projectAll b := by
  rw [FastEnd.projectAll,accFast]
  rfl
theorem massLite : FastEnd.fastMass=fastMass := by
  funext b x y z w
  simp only [FastEnd.fastMass,fastMass,projChunk,FastEnd.projChunk,projectAllLite]
theorem totalLite : PairLite.totalCost = projectTotal := by
  funext b f
  simp only [PairLite.totalCost,projectTotal,totalFast,massLite]
theorem fallLite (n a : ℕ) : PairLite.fall n a = n.descFactorial a := by
  induction a with
  | zero => rfl
  | succ j ih => rw [PairLite.fall,Nat.descFactorial_succ,ih]

variable (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (R : ℕ) (m d : Masks.Mask)
theorem termLite (x y z w : ℕ) :
    PairLite.calcTerm u b k n v R m x y z w = calcTerm u b k n v R m x y z w := by
  simp only [PairLite.calcTerm,calcTerm,PairLite.center,center,PairLite.offer0,offer0,
    PairLite.offer1,offer1,PairLite.offer2,offer2,PairLite.offer3,offer3,fallLite,cntFast]
  rfl
theorem sumLite :
    PairLite.calcSum u b k n v R m d = rankEval u b k n v R m d := by
  rw [calcSumEq]
  simp only [PairLite.calcSum,calcSum,totalLite,termLite]
  rfl
#print axioms sumLite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
