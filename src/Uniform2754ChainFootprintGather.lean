import Alias29ContactsPairPermute
import Uniform2754ChainPrefixProofKernel

/-! Sum a binomial split before the signed threshold calculation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
open Finset _root_.Alias29
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def mixN (d : ℕ) (f : ℕ → ℕ) := ∑ e ∈ range (d+1), d.choose e * f e
def mixZ (d : ℕ) (f : ℕ → ℤ) := ∑ e ∈ range (d+1), (d.choose e : ℤ) * f e

theorem mixCast (d : ℕ) (f : ℕ → ℕ) :
    (mixN d f : ℤ) = mixZ d (fun e => (f e : ℤ)) := by
  simp [mixN,mixZ]

theorem mixTotal (d q : ℕ) (f : ℕ → ℕ → ℤ) :
    mixZ d (fun e => FastRows.total (f e) q) =
      FastRows.total (fun j => mixZ d (fun e => f e j)) q := by
  induction q with
  | zero => simp [FastRows.total,mixZ]
  | succ q ih => simp only [FastRows.total,mixZ,mul_add,sum_add_distrib] at ih ⊢; rw [ih]

theorem mixLinear (d : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    mixZ d (fun e => a*f e) = a*mixZ d f := by
  simp only [mixZ,mul_sum,mul_left_comm a]

theorem mixCost (b d : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    mixZ d (fun e => PairLite.totalCost b (f e)) =
      PairLite.totalCost b (fun x y z w => mixZ d (fun e => f e x y z w)) := by
  simp only [PairLite.totalCost,mixTotal]
  apply congrArg (fun f => FastRows.total f 10)
  funext x
  apply congrArg (fun f => FastRows.total f 10)
  funext y
  apply congrArg (fun f => FastRows.total f 10)
  funext z
  apply congrArg (fun f => FastRows.total f 10)
  funext w
  split
  · simp [mixZ]
  · exact mixLinear _ _ _

theorem fall_eq (n m : ℕ) : PairLite.fall n m = n.descFactorial m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [PairLite.fall, ih, Nat.descFactorial_succ]

theorem power_eq (n x : ℕ) : PairLite.power n x = x^n := by
  cases n <;> simp [PairLite.power]

def fused (d l h low high part : ℕ) :=
  let fee := PairLite.fall d (l+h)
  if fee=0 then 0 else if part=0 then 0 else
    fee * (low+high)^(d-(l+h)) * part

theorem fused_eq (d l h low high part : ℕ) :
    mixN d (fun e => PairLite.fall (d-e) h * PairLite.fall e l *
      (PairLite.power 0 1 * (PairLite.power (d-e-h) high * PairLite.power (e-l) low)) * part) =
      fused d l h low high part := by
  have f : fused d l h low high part =
      d.descFactorial (l+h)*(low+high)^(d-(l+h))*part := by
    simp only [fused,fall_eq]
    split_ifs <;> simp_all
  rw [f,←mergePowers,sum_mul]
  unfold mixN
  apply sum_congr rfl
  intro e _
  simp only [power_eq,pow_zero,fall_eq]
  ac_rfl

def split (d e : ℕ) (a : Bool) := if a then d-e else e

open PairLite in
def term (u b d : ℕ) (v : Bool) (R : ℕ) (m : PairLite.Mask) (x y z w : ℕ) :=
  let s := starts u b
  let a := offer0 b v R x y z w
  let c := offer1 b v R x y z w
  let e := offer2 b v R x y z w
  let f := offer3 b v R x y z w
  let low := factorAt (decide (0<s)) a + factorAt (decide (1<s)) c
  let high := factorAt (decide (2<s)) e + factorAt (decide (3<s)) f
  let part := PairLite.reserve (m 0) (decide (0<s)) b a * (PairLite.reserve (m 1) (decide (1<s)) b c *
    (PairLite.reserve (m 2) (decide (2<s)) b e * PairLite.reserve (m 3) (decide (3<s)) b f))
  let h := roleCount m true
  let l := roleCount m false
  fused d l h low high part

theorem term_eq (u b d : ℕ) (v : Bool) (R : ℕ) (m : PairLite.Mask) (x y z w : ℕ) :
    mixN d (fun e => PairLite.calcTerm u b 0 (split d e) v R m x y z w) =
      term u b d v R m x y z w := by
  simp only [PairLite.calcTerm,split,if_true,Bool.false_eq_true,if_false,term]
  exact fused_eq _ _ _ _ _ _

def gatherSum (u b d : ℕ) (v : Bool) (R T L : ℕ) (m a : PairLite.Mask) :=
  PairLite.totalCost b fun x y z w =>
    let j := PairLite.calcOrient b a x y z w
    if j=0 then 0 else
      j * (term u b d v R m x y z w * PairLite.series (T*PairLite.center b R x y z w) L : ℕ)

theorem mixScale (d t : ℕ) (f : ℕ → ℕ) :
    mixZ d (fun e => ((f e * t : ℕ) : ℤ)) = ((mixN d f * t : ℕ) : ℤ) := by
  simp only [mixZ,mixN,sum_mul,Nat.cast_sum,Nat.cast_mul,mul_assoc]

theorem gatherSum_eq (u b d : ℕ) (v : Bool) (R T L : ℕ) (m a : PairLite.Mask) :
    mixZ d (fun e => PairLite.summed u b (split d e) v R T L m a) =
      gatherSum u b d v R T L m a := by
  simp only [PairLite.summed,gatherSum,mixCost]
  apply congrArg (PairLite.totalCost b)
  funext x y z w
  split
  · simp [mixZ]
  · rw [mixLinear,mixScale,term_eq]

def Lifted (u b R T L : ℕ) := ∀ n v m a,
  (PairLite.gathered u b n v R T L m a : ℤ) = PairLite.summed u b n v R T L m a

def mixGather (u b d : ℕ) (v : Bool) (R T L : ℕ) (m a : PairLite.Mask) :=
  let t := FastRows.cap b + 1
  if term u b d v R m t t t t = 0 then 0 else (gatherSum u b d v R T L m a).toNat

theorem skip (d : ℕ) (f g : ℕ → ℕ) (hf : mixN d f = 0)
    (step : ∀ e, f e = 0 → g e = 0) : mixN d g = 0 := by
  apply sum_eq_zero
  intro e he
  have le := single_le_sum (s := range (d+1)) (f := fun j => d.choose j * f j)
    (fun _ _ => Nat.zero_le _) he
  rw [show (∑ j ∈ range (d+1), d.choose j * f j) = 0 from hf] at le
  rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero le) with l|r
  · rw [l,zero_mul]
  · rw [step e r,mul_zero]

theorem mixGather_eq (u b d : ℕ) (v : Bool) (R T L : ℕ) (m a : PairLite.Mask)
    (lifted : Lifted u b R T L) :
    mixN d (fun e => PairLite.gathered u b (split d e) v R T L m a) =
      mixGather u b d v R T L m a := by
  rw [mixGather]
  split
  · rename_i h
    rw [← term_eq] at h
    refine skip _ _ _ h ?_
    intro e he
    rw [PairLite.gathered,PairLite.freeAt,he,mul_zero,if_pos rfl]
  · rw [← gatherSum_eq]
    have he : (fun e => PairLite.summed u b (split d e) v R T L m a) =
        (fun e => (PairLite.gathered u b (split d e) v R T L m a : ℤ)) :=
      funext fun _ => (lifted _ _ _ _).symm
    rw [he,←mixCast,Int.toNat_natCast]

def Thin (u b R T L : ℕ) := ∀ n m a,
  PairLite.gathered u b n true R T L m a ≤ PairLite.gathered u b n false R T L m a

def first (i a c r : Bool) : PairLite.Mask :=
  fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r

def pay (used : Bool) (g : Bool → ℕ) :=
  if used then g false else 2*(g false+g true)

def each (u b : ℕ) (n : Bool → ℕ) (R T L : ℕ) (i a c r o : Bool) :=
  pay (i || a || c || r) (fun v =>
    PairLite.gathered u b n v R T L (first i a c r) (first a c r o))

def fromMix (u b d R T L : ℕ) (i a c r o : Bool) :=
  pay (i || a || c || r) (fun v =>
    mixGather u b d v R T L (first i a c r) (first a c r o))

theorem each_eq (u b : ℕ) (n : Bool → ℕ) (R T L : ℕ) (i a c r o : Bool)
    (thin : Thin u b R T L) :
    quoted u b n R T L i a c r o 0 + quoted u b n R T L i a c r o 1 +
      quoted u b n R T L i a c r o 2 = each u b n R T L i a c r o := by
  have small := thin n (first i a c r) (first a c r o)
  let g := fun v => PairLite.gathered u b n v R T L (first i a c r) (first a c r o)
  let y := i || a || c || r
  let f := fun z : ℕ => if y then (if z=2 then g false else 0)
    else if z=0 then 4*g true else if z=1 then 2*(g false-g true) else 0
  change f 0 + f 1 + f 2 = pay y g
  change g true ≤ g false at small
  by_cases h : y = true <;> simp [pay,f,h]
  omega

theorem mix_add (d : ℕ) (f g : ℕ → ℕ) :
    mixN d (fun e => f e + g e) = mixN d f + mixN d g := by
  simp only [mixN,mul_add,sum_add_distrib]

theorem pay_eq (d : ℕ) (y : Bool) (G : ℕ → Bool → ℕ) :
    mixN d (fun e => pay y (G e)) = pay y (fun v => mixN d (fun e => G e v)) := by
  cases y
  · simp only [pay,Bool.false_eq_true,if_false,two_mul,mix_add]
  · rfl

theorem each_mix (u b d R T L : ℕ) (i a c r o : Bool) (lifted : Lifted u b R T L) :
    mixN d (fun e => each u b (split d e) R T L i a c r o) =
      fromMix u b d R T L i a c r o := by
  simp only [each,fromMix,pay_eq,mixGather_eq _ _ _ _ _ _ _ _ _ lifted]

def eight (f : Bool → Bool → Bool → ℕ) :=
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

theorem eight_add (f g : Bool → Bool → Bool → ℕ) :
    eight f + eight g = eight (fun a c r => f a c r + g a c r) := by
  simp only [eight]
  ac_rfl

def matrixAll (u b e l R T L : ℕ) (i o : Bool) :=
  matrix u b e l R T L i o 0 + matrix u b e l R T L i o 1 + matrix u b e l R T L i o 2

theorem all_eq (u b e l R T L : ℕ) (i o : Bool) (thin : Thin u b R T L) :
    matrixAll u b e l R T L i o =
    eight (fun a c r => each u b (fun j => if j then l else e) R T L i a c r o) := by
  let f := fun z a c r => quoted u b (fun j => if j then l else e) R T L i a c r o z
  change eight (f 0) + eight (f 1) + eight (f 2) = _
  rw [eight_add,eight_add]
  apply congrArg eight
  funext a c r
  exact each_eq _ _ _ _ _ _ _ _ _ _ _ thin

def pooled (u b d R T L : ℕ) (i o : Bool) :=
  eight (fun a c r => fromMix u b d R T L i a c r o)

theorem pooled_eq (u b d R T L : ℕ) (i o : Bool)
    (lifted : Lifted u b R T L) (thin : Thin u b R T L) :
    mixN d (fun e => matrixAll u b e (d-e) R T L i o) =
      pooled u b d R T L i o := by
  have hs (e : ℕ) : matrixAll u b e (d-e) R T L i o =
      eight (fun a c r => each u b (split d e) R T L i a c r o) :=
    all_eq _ _ _ _ _ _ _ _ _ thin
  simp only [hs,pooled,eight,mix_add,each_mix _ _ _ _ _ _ _ _ _ _ _ lifted]

#print axioms pooled_eq

abbrev Quad := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Grid := ℕ → ℕ → ℕ → ℕ → ℤ
abbrev SetUp := List Quad → List Quad

def scan (f : ℕ → SetUp) : ℕ → SetUp
  | 0 => fun s => s
  | j+1 => fun s => f j (scan f j s)

def store (b x y z w : ℕ) (s : List Quad) :=
  let c := FastEnd.fastMass b x y z w
  if c=0 then s else (c,x,y,z,w)::s

def points (b : ℕ) :=
  scan (fun x => scan (fun y => scan (fun z => scan (store b x y z) 10) 10) 10) 10 []

def wrap (F : Grid) : List Quad → ℤ
  | [] => 0
  | (c,x,y,z,w)::s => wrap F s + c * F x y z w

theorem wrap_scan (F : Grid) (f : ℕ → SetUp) (n : ℕ) (s : List Quad) (g : ℕ → ℤ)
    (step : ∀ j t, wrap F (f j t) = wrap F t + g j) :
    wrap F (scan f n s) = wrap F s + FastRows.total g n := by
  induction n with
  | zero => simp [scan,FastRows.total]
  | succ n ih => rw [scan,step,ih,FastRows.total,add_assoc]

theorem wrap_ok (b : ℕ) (F : Grid) :
    wrap F (points b) = PairLite.totalCost b F := by
  unfold points PairLite.totalCost
  rw [← zero_add (FastRows.total _ _)]
  refine wrap_scan _ _ _ _ _ ?_
  intro x t
  refine wrap_scan _ _ _ _ _ ?_
  intro y s
  refine wrap_scan _ _ _ _ _ ?_
  intro z r
  refine wrap_scan _ _ _ _ _ ?_
  intro w q
  simp only [store]
  split
  · simp
  · rfl

def sparseSum (u b d : ℕ) (v : Bool) (R T L : ℕ) (m a : PairLite.Mask) :=
  wrap (fun x y z w =>
    let j := PairLite.calcOrient b a x y z w
    if j=0 then 0 else
      j * (term u b d v R m x y z w * PairLite.series (T*PairLite.center b R x y z w) L : ℕ)) (points b)

def sparseGather (u b d : ℕ) (v : Bool) (R T L : ℕ) (m a : PairLite.Mask) :=
  let t := FastRows.cap b + 1
  if term u b d v R m t t t t = 0 then 0 else (sparseSum u b d v R T L m a).toNat

def fromSparse (u b d R T L : ℕ) (i a c r o : Bool) :=
  pay (i || a || c || r) (fun v =>
    sparseGather u b d v R T L (first i a c r) (first a c r o))

def sparse (u b d R T L : ℕ) (i o : Bool) :=
  eight (fun a c r => fromSparse u b d R T L i a c r o)

theorem sparse_eq : sparse = pooled := by
  funext u b d R T L i o
  simp only [sparse,pooled,fromSparse,fromMix,sparseGather,mixGather,sparseSum,gatherSum,wrap_ok]

#print axioms sparse_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
