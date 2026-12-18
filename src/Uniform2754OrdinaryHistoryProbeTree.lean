import Uniform2754OrdinaryHistoryProbeSingle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Observe
abbrev TestBit := {q : Atom // allowedAtom q}
inductive Tree (n : ℕ) where
  | accept
  | reject
  | ask (i : Fin n) (q : TestBit) (yes no : Tree n)

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket)
abbrev Laws (n : ℕ) := Fin n → Factors

def fee (F : Laws n) (x : Bucket n) := ∏ h,(F h).amount k (x h)
def changeLaw (F : Laws n) (i : Fin n) (B : Factors) : Laws n :=
  fun h => if h=i then (F h).times B else F h

theorem feeChange (F : Laws n) (x : Bucket n) (i : Fin n) (B : Factors) :
    fee k (changeLaw F i B) x = fee k F x * B.amount k (x i) := by
  have g (h : Fin n) : ((changeLaw F i B) h).amount k (x h) =
      (F h).amount k (x h) * (if h=i then B.amount k (x i) else 1) := by
    by_cases e : h=i <;> simp [changeLaw,e,Factors.timesEq]
  unfold fee
  simp_rw [g]
  rw [prod_mul_distrib]
  simp

def lawPrice (F : Laws n) :=
  ∏ h,avg (fun x => (F h).tableStep 11 (startVertex k x))

theorem feeMean (F : Laws n) :
    lawPrice k F = avg (fee k F) := by
  unfold lawPrice
  simp_rw [←Factors.dpPrice,←Factors.factorMean]
  unfold avg fee
  rw [prod_div_distrib,Fintype.prod_sum (fun h z => (F h).amount k z)]
  simp only [Bucket,Fintype.card_fun,prod_const,Nat.cast_pow,card_univ]

def outcome (x : Bucket n) : Tree n → ℚ
  | .accept => 1
  | .reject => 0
  | .ask i q y z => if fires k j r (x i) q.val then outcome x y else outcome x z

def price : Tree n → Laws n → ℚ
  | .accept,F => lawPrice k F
  | .reject,_ => 0
  | .ask i q y z,F => price y (changeLaw F i (hit k r q.val)) +
      price z (changeLaw F i (smooth k r {q.val} 0))

theorem treePrice (t : Tree n) (F : Laws n) :
    price k r t F = avg (fun x => fee k F x * outcome k j r x t) := by
  induction t generalizing F with
  | accept => simp [price,outcome,feeMean]
  | reject => simp [price,outcome,avgConst]
  | ask i q y z ih il =>
    rw [price,ih,il]
    unfold avg
    rw [←add_div,←sum_add_distrib]
    apply congrArg (fun a : ℚ => a / _)
    apply sum_congr rfl
    intro x _
    simp only [outcome]
    rw [feeChange,feeChange,hitAmount _ _ _ _ j q.property,
      silence _ _ _ j _ (by simpa using q.property)]
    by_cases e : fires k j r (x i) q.val <;> simp [Masks.ind,e]

#print axioms treePrice
end Observe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
