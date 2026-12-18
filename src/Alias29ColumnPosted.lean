import Alias29ColumnShort
namespace Short2755.Primary.RootGame.Alias29.External.Wide
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.Digest (Answer)
open CellChoice.Build
variable (a : SetData) {Msg : Type} [DecidableEq Msg] (u : Key) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample (game a u) adv q (2^40) w
variable [Fintype Msg]
theorem posted_main (base : Base) (hw : 2^40+w.cap ≤ Weak.Nmax)
    (he : (U).law.ev (early a u adv q w) ≤ q*(1/10/2^127)) :
    Stopped.posted (game a u) adv q ≤
      ENNReal.ofReal ((2999/1000 * allowanceAt q : ℚ):ℝ) := by
  refine (Stopped.posted_le q (2^40) w (game a u) adv (.inl rfl)).trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr ?_))
  refine (RootGame.mono _ (g:=fun i =>
    q * (Alt131.c + Alt131.acc * density a (history a u adv q w i)) + early a u adv q w i) ?_).trans ?_
  · intro i
    let z := history a u adv q w i
    obtain ⟨l,b,_⟩ := rates (game a u) z
    exact add_le_add ((Stopped.bounds l b q).2.trans
      (mul_le_mul_of_nonneg_left (fresh a u z) (Nat.cast_nonneg q))) le_rfl
  rw [RootGame.add,RootGame.mul,RootGame.add,RootGame.const,RootGame.mul,density_mean]
  refine (add_le_add (mul_le_mul_of_nonneg_left (numeric a base _ hw) (Nat.cast_nonneg q)) he).trans ?_
  linarith only [Weak.room q,Nat.cast_nonneg (α:=ℚ) q]

theorem postedBound (base : Base) (low : 1 ≤ q) (hi : q ≤ 2^127) :
    Stopped.posted (game a u) adv q ≤
      ENNReal.ofReal ((2999/1000 * allowanceAt q : ℚ):ℝ) := by
  by_cases small : q ≤ 2^48
  · exact posted_main a u adv q Sm.w base (by decide +kernel) (earlyShort a u adv q Sm.w base low small rfl)
  obtain ⟨z,hz,l,h⟩ := tightCovered q (by omega) hi
  have := (PrefixMean.numeric z hz).1
  exact posted_main a u adv q z base (by unfold Weak.Nmax;omega)
    (reg a u adv q z hz l (by omega) h base)
#print axioms Wide.postedBound
end
end Short2755.Primary.RootGame.Alias29.External.Wide

namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (u : Key) (adv : Adv Salt Msg Answer) (q n : ℕ)
include L in
theorem Ledger.postedFixed (low : 1 ≤ q) (hi : q ≤ 2^127) :
    Stopped.posted u.model.game adv q ≤
      ENNReal.ofReal (allowanceAt q:ℝ) := by
  have t := Stopped.allQueries oneKey (fun _ => u) (fun _ => adv) q x y low hi
    L.pool L.hd L.mean L.reg L.hc L.nx L.ny L.localPrice
  unfold Stopped.splitRisk at t
  rw [Fintype.sum_unique,show oneKey.wt default = 1 from rfl,Rat.cast_one,ENNReal.ofReal_one,one_mul] at t
  exact t

def postedConditionalPay (f : Failures) :=
  if h : strong f then
    Stopped.posted (strongKey u f h).model.game adv q
  else if w : usable f then
    Stopped.posted (Wide.game (Wide.data w) u) adv q +
      ENNReal.ofReal ((1-(Wide.tries w u.t)^n : ℚ):ℝ)
  else 1
include L in
theorem Ledger.postedWeak (f : Failures) (nw : ¬strong f) (w : usable f)
    (lo : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41) :
    postedConditionalPay u adv q n f ≤ ENNReal.ofReal ((3*allowanceAt q:ℚ):ℝ) := by
  rw [postedConditionalPay,dif_neg nw,dif_pos w]
  have t := Wide.postedBound (Wide.data w) u adv q (L.base u adv) lo hi
  have p := ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (Wide.repeated w u.t n hn))
  refine (add_le_add t p).trans ?_
  have h := allowancePos q
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr (by positivity)),
    ←Rat.cast_add]
  apply ENNReal.ofReal_le_ofReal
  apply (Rat.cast_le (K:=ℝ)).mpr
  have z : (1:ℚ) ≤ q := by exact_mod_cast lo
  linarith only [Weak.room q,z]
#print axioms Ledger.postedWeak
#print axioms Ledger.postedFixed
end
end Short2755.Primary.RootGame.Alias29.External

namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
variable {K : Type} (keys : ProbComp K) (f : K → Failures) (u : K → Key)
    (adv : K → Adv Salt Msg Answer) (q n : ℕ)
open Refined (reducedTier)
def postedBillAt (k : K) :=
  postedConditionalPay (u k) (adv k) q n (f k) + extraRetry (u k) n (f k)

include L in
theorem Ledger.postedMixture (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) :
    expectedValue keys (postedBillAt f u adv q n) ≤
      ENNReal.ofReal ((reducedTier*allowanceAt q+1/2^160+1/2^348:ℚ):ℝ) := by
  let score := fun k => postedConditionalPay (u k) (adv k) q n (f k)
  have bound := Refined.blend keys f laws score _ (allowancePos q)
    (fun k h => by
      unfold score postedConditionalPay
      rw [dif_pos h]
      exact L.postedFixed (strongKey (u k) (f k) h) (adv k) q low hi)
    (fun k nw w => L.postedWeak (u k) (adv k) q n (f k) nw w low hi hn)
    (fun k bad => by
      have e : ¬strong (f k) := by
        intro h
        unfold usable at bad
        unfold strong at h
        omega
      simp only [score,postedConditionalPay,dif_neg e,dif_neg bad,le_rfl])
  have z : expectedValue keys (fun k => extraRetry (u k) n (f k)) ≤
      ENNReal.ofReal ((1/2^348:ℚ):ℝ) := by
    rw [←ev_const keys (ENNReal.ofReal ((1/2^348:ℚ):ℝ))]
    apply expectedValue_mono
    intro k
    unfold extraRetry
    split
    next h => exact ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (Search.retries _ n hn))
    · exact bot_le
  have nn : 0 ≤ reducedTier := by decide +kernel
  have pa := allowancePos q
  unfold postedBillAt
  rw [expectedValue_add,Rat.cast_add,ENNReal.ofReal_add
    (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr (by positivity))]
  exact add_le_add bound z

open Alt131.Bucket
#print axioms Ledger.postedMixture
end
end Short2755.Primary.RootGame.Alias29.External

namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
variable {K : Type} (keys : ProbComp K) (f : K → Failures) (u : K → Key)
    (adv : K → Adv Salt Msg Answer) (q n : ℕ)
open Refined (reducedTier)
open Alt131.Bucket
include L in
theorem Ledger.postedWithRotation (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) (actual gap : K → ℝ≥0∞)
    (rest : expectedValue keys (fun k => actual k - (postedBillAt f u adv q n k + gap k)) ≤
      ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ)) :
    (expectedValue keys actual).toReal + (rotationCost q:ℝ) ≤
      ((tier*allowanceAt q+1/2^160+1/2^348+residualBudget:ℚ):ℝ) := by
  let z := postedBillAt f u adv q n
  have h := L.postedMixture keys f u adv q n low hi hn laws
  have b : expectedValue keys actual ≤
      ENNReal.ofReal ((reducedTier*allowanceAt q+1/2^160+1/2^348+lossCap q+residualBudget:ℚ):ℝ) := by
    refine le_trans (b:=expectedValue keys (fun k => z k + gap k + (actual k-(z k+gap k)))) ?_ ?_
    · apply expectedValue_mono
      intro k
      rw [add_comm]
      exact tsub_le_iff_right.mp le_rfl
    rw [expectedValue_add,expectedValue_add]
    refine (add_le_add (add_le_add h small) rest).trans ?_
    have a0 := allowancePos q
    have p : 0 ≤ reducedTier := by decide +kernel
    have r : 0 ≤ residualBudget := by decide +kernel
    have s : 0 ≤ lossCap q := by unfold lossCap; positivity
    rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr s),
      ←Rat.cast_add,←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr r),
      ←Rat.cast_add]
  have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  have a0 := allowancePos q
  have p : 0 ≤ reducedTier := by decide +kernel
  have r : 0 ≤ residualBudget := by decide +kernel
  have s : 0 ≤ lossCap q := by unfold lossCap; positivity
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (by positivity))] at e
  refine (add_le_add e le_rfl).trans ?_
  rw [←Rat.cast_add]
  exact (Rat.cast_le (K:=ℝ)).mpr (by linarith only [roomForRotation q])

#print axioms Ledger.postedWithRotation
end
end Short2755.Primary.RootGame.Alias29.External

namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
variable {K : Type} (keys : ProbComp K) (f : K → Failures) (u : K → Key)
    (adv : K → Adv Salt Msg Answer) (q n : ℕ)
open Refined (reducedTier)
open Alt131.Bucket
open _root_.Alias29.Shortage (Ans)
include L in
theorem Ledger.postedRaw {J I : Type} [Fintype J] [Fintype I] (sites : Fintype.card J ≤ 21549)
    (α : Law I) (p : I → Column.Policy J) (reward : I → (J → Ans) → Ans → ℚ)
    (nonneg : ∀ i x y, 0 ≤ reward i x y)
    (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) (actual gap : K → ℝ≥0∞)
    (rest : expectedValue keys (fun k => actual k - (postedBillAt f u adv q n k + gap k)) ≤
      ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ))
    (bridge : (Column.rectangleAvg α p reward : ℝ) ≤
      (CellChoice.Build.padded q 0:ℝ) + (biasFactor:ℝ)*(expectedValue keys actual).toReal) :
    Column.originalAvg α p reward ≤ q*(1/2^127) := by
  have h := L.postedWithRotation keys f u adv q n low hi hn laws actual gap rest small
  apply Column.finish α p reward nonneg sites (by positivity)
  apply le_trans _ (tierPad q low)
  change Primary.allowance * _ + rotationCost q ≤ _
  refine (add_le_add le_rfl (payRotation q)).trans ?_
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by decide +kernel)
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add,Rat.cast_mul]
  refine (add_le_add bridge le_rfl).trans ?_
  rw [add_assoc,←mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ biasFactor)))
#print axioms Ledger.postedRaw
end
end Short2755.Primary.RootGame.Alias29.External
