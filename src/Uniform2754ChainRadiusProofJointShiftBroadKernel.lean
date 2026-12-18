import Uniform2754ChainRadiusProofJointShiftCoarseLean
import Alias29ContactsPairGatherRead
import Uniform2754ChainPrefixProofCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

def baseSum (f : ℕ → ℕ) (T : ℕ) : ℕ → ℕ
  | 0 => f 0
  | k+1 => baseSum f T k + f (k+1) * T^(k+1)

theorem baseSumEq (f : ℕ → ℕ) (T L : ℕ) :
    baseSum f T L = poly (L+1) T f := by
  induction L with
  | zero => simp [baseSum,poly]
  | succ L ih =>
      rw [baseSum,ih,poly,poly]
      exact (sum_range_succ _ _).symm

theorem baseFree (u b : ℕ) (n : Bool → ℕ) (v : Bool) (R T L : ℕ) (m : Masks.Mask) :
    baseSum (fun k => PairLite.freeAt u b k n v R m) T L =
      poly (L+1) T (fun k => freeCode u b k n (fromBits m) v R) := by
  rw [baseSumEq]
  simp only [poly]
  exact sum_congr rfl fun k _ => congrArg (· * T^k)
    (by simpa only [fromBits,Equiv.apply_symm_apply] using freeAtEq u b k n v R (fromBits m))

theorem freeThin (u b k : ℕ) (n : Bool → ℕ) (R : ℕ) (m : Mask) :
    freeCode u b k n m true R ≤ freeCode u b k n m false R := by
  rw [←natTotal,←natTotal]
  exact sum_le_sum fun d _ => thinCode u b k n R m d

def broadQuote (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) (tag : Nat) :=
  let m : Masks.Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let g := fun v => baseSum (fun k => PairLite.freeAt u b k n v R m) T L
  if seen || a || c || r || out then
    if i || a || c || r then 2*g true*(if 3=tag then 1 else 0) + (g false-g true)*(if 2=tag then 1 else 0)
    else 8*g true*(if 0=tag then 1 else 0) + 4*(g false-g true)*(if 1=tag then 1 else 0)
  else 0

def broadMatrix (u b e l : Nat) (R T L : Nat) (i seen out : Bool) (tag : Nat) :=
  let n := fun a => if a then l else e
  let f := fun a c r => broadQuote u b n R T L i seen a c r out tag
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

theorem broadQuoteEq (u b : ℕ) (n : Bool → ℕ) (R T L : ℕ) (i seen a c r out : Bool) (tag : Fin 4) :
    broadQuote u b n R T L i seen a c r out tag.val =
      poly (L+1) T (fun k =>
        if paid seen (fromBits ![a,c,r,out]) then
          portion (fromBits ![i,a,c,r])
            (freeCode u b k n (fromBits ![i,a,c,r]) false R)
            (freeCode u b k n (fromBits ![i,a,c,r]) true R)
            (fun v => if v=tag.val then 1 else 0)
        else 0) := by
  have y (p q s t : Bool) : (fromBits ![p,q,s,t]).Nonempty ↔ (p || q || s || t)=true := by
    simp [fromBits,masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  have z : paid seen (fromBits ![a,c,r,out]) = (seen || a || c || r || out) := by
    simp [paid,y,Bool.or_assoc]
  have f (p q s t : Bool) : (fun j : Fin 4 =>
      if j.val=0 then p else if j.val=1 then q else if j.val=2 then s else t) =
      (![p,q,s,t]:Masks.Mask) := by funext j;fin_cases j <;> rfl
  by_cases he : (seen || a || c || r || out)=true
  · simp only [z,he,if_true]
    rw [portionPoly _ _ _ _ _ _ (fun j _ => freeThin u b j n R _),←baseFree,←baseFree]
    simp only [broadQuote,he,if_true,f,portion,y]
  simp [broadQuote,he,z,poly]

variable (u b e l R T L : ℕ) (i seen out : Bool) (tag : Fin 4)
theorem broadMatrixEq :
    broadMatrix u b e l R T L i seen out tag.val =
      poly (L+1) T (fun k => upperEval u b k (lanes e l) i seen out tag R) := by
  let F := fun k m d => if paid seen d then
    portion m (freeCode u b k (lanes e l) m false R)
      (freeCode u b k (lanes e l) m true R) (fun v => if v=tag.val then 1 else 0) else 0
  let V := fun k => ∑ w : Mask, if pending w=out then F k (needMask i w) w else 0
  have hv (k : ℕ) : upperEval u b k (lanes e l) i seen out tag R = V k := by
    simp only [upperEval,V,F,ite_and]
  simp only [hv,V,splitPending]
  simp only [broadMatrix,broadQuoteEq,poly,trio,F,add_mul,sum_add_distrib]
  rfl


#print axioms broadMatrixEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
