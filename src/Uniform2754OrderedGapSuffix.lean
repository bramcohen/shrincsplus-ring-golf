import Alias29ContactsPairRankLiteEq
import Uniform2754OrderedGapWeightTicket

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

def plane (f : ℕ → ℕ → ℤ) : ℤ :=
  FastRows.total (fun x => FastRows.total (f x) 10) 10

theorem plane_eq (f : ℕ → ℕ → ℤ) :
    plane f = ∑ x ∈ range 10, ∑ y ∈ range 10, f x y := by
  have e (g : ℕ → ℤ) (n : ℕ) : FastRows.total g n = ∑ i ∈ range n, g i := by
    induction n with
    | zero => simp [FastRows.total]
    | succ n ih => rw [FastRows.total,ih,sum_range_succ]
  simp only [plane,e]

theorem transpose (b : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℤ) :
    totalCost b G = plane fun z w => plane fun x y =>
      (FastEnd.fastMass b x y z w : ℤ) * G x y z w := by
  have e (g : ℕ → ℤ) (n : ℕ) : FastRows.total g n = ∑ i ∈ range n, g i := by
    induction n with
    | zero => simp [FastRows.total]
    | succ n ih => rw [FastRows.total,ih,sum_range_succ]
  simp only [totalCost,plane_eq,e]
  conv_lhs =>
    arg 2; ext x
    rw [sum_comm]
    arg 2; ext z
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split
  · rename_i h;rw [h];simp
  rfl

variable (u b R : ℕ) (m d : Masks.Mask)
def right (z w : ℕ) :=
  let s := PairLite.starts u b
  factorAt (decide (2<s)) (PairLite.offer2 b false R 0 0 z w) +
  factorAt (decide (3<s)) (PairLite.offer3 b false R 0 0 z w)

def left (x y z w : ℕ) :=
  let s := PairLite.starts u b
  factorAt (decide (0<s)) (PairLite.offer0 b false R x y z w) +
  factorAt (decide (1<s)) (PairLite.offer1 b false R x y z w)

def fee (x y z w : ℕ) :=
  let s := PairLite.starts u b
  PairLite.reserve (m 0) (decide (0<s)) b (PairLite.offer0 b false R x y z w) *
  (PairLite.reserve (m 1) (decide (1<s)) b (PairLite.offer1 b false R x y z w) *
  (PairLite.reserve (m 2) (decide (2<s)) b (PairLite.offer2 b false R 0 0 z w) *
   PairLite.reserve (m 3) (decide (3<s)) b (PairLite.offer3 b false R 0 0 z w)))

def charge (x y z w : ℕ) : ℤ :=
  let c := FastEnd.fastMass b x y z w
  if c=0 then 0 else
  let a := calcOrient b d x y z w
  if a=0 then 0 else (c:ℤ) * a * fee u b R m x y z w

def moment (k l z w : ℕ) : ℤ :=
  plane fun x y =>
    let c := charge u b R m d x y z w
    if c=0 then 0 else c * (PairLite.center b R x y z w ^ k * left u b R x y z w ^ l : ℕ)

def table (k : ℕ) (n : Bool → ℕ) : ℤ :=
  let h := PairLite.roleCount m true
  let l := PairLite.roleCount m false
  let a := fall (n true) h * fall (n false) l
  if a=0 then 0 else (a:ℤ) * plane fun z w =>
    moment u b R m d k (n false-l) z w * (right u b R z w ^ (n true-h) : ℕ)

theorem table_eq (k : ℕ) (n : Bool → ℕ) :
    table u b R m d k n = rankEval u b k n false R m d := by
  rw [←RapidRank.sumLite,calcSum,transpose]
  unfold table
  dsimp only
  rw [show ∀ (a : ℕ) (v : ℤ), (if a=0 then 0 else (a:ℤ)*v)=(a:ℤ)*v from by
    intro a v;split
    · subst a;simp
    rfl]
  simp only [moment,plane_eq,mul_sum,sum_mul]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [charge]
  by_cases hc : FastEnd.fastMass b x y z w = 0
  · simp [hc]
  by_cases ha : calcOrient b d x y z w = 0
  · simp [ha]
  have p (a t : ℕ) : power a t = t^a := by unfold power;split;subst a;rfl;rfl
  have zero (a v : ℤ) : (if a=0 then 0 else a*v)=a*v := by
    split
    · subst a;simp
    rfl
  simp only [if_neg hc,if_neg ha,zero,calcTerm,p,right,left,fee,Nat.cast_mul]
  rw [show PairLite.offer2 b false R x y z w = PairLite.offer2 b false R 0 0 z w by rfl,
    show PairLite.offer3 b false R x y z w = PairLite.offer3 b false R 0 0 z w by rfl]
  ring

#print axioms table_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
