import Uniform2754ChainRadiusProofJointShiftPolyMode
import Alias29ContactsPairGatherRead
import Uniform2754ChainPrefixProofCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

def modeQuote (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) (tag : Nat) :=
  let m : Masks.Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : Masks.Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  let g := fun v => PairLite.gathered u b n v R T L m d
  if seen || a || c || r || out then
    if i || a || c || r then 2*g true*(if 3=tag then 1 else 0) + (g false-g true)*(if 2=tag then 1 else 0)
    else 8*g true*(if 0=tag then 1 else 0) + 4*(g false-g true)*(if 1=tag then 1 else 0)
  else 0

def modeMatrix (u b e l : Nat) (R T L : Nat) (i seen out : Bool) (tag : Nat) :=
  let n := fun a => if a then l else e
  let f := fun a c r => modeQuote u b n R T L i seen a c r out tag
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

theorem modeQuoteEq (u b : ℕ) (n : Bool → ℕ) (R T L : ℕ) (i seen a c r out : Bool) (tag : Fin 4) :
    modeQuote u b n R T L i seen a c r out tag.val =
      poly (L+1) T (fun k =>
        if paid seen (fromBits ![a,c,r,out]) then
          portion (fromBits ![i,a,c,r])
            (natCode u b k n (fromBits ![i,a,c,r]) false (fromBits ![a,c,r,out]) R)
            (natCode u b k n (fromBits ![i,a,c,r]) true (fromBits ![a,c,r,out]) R)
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
    rw [portionPoly _ _ _ _ _ _ (fun j _ => thinCode u b j n R _ _),←gatheredBits,←gatheredBits]
    simp only [modeQuote,he,if_true,f,portion,y]
  simp [modeQuote,he,z,poly]

variable (u b e l R T L : ℕ) (i seen out : Bool) (tag : Fin 4)
theorem modeMatrixEq :
    modeMatrix u b e l R T L i seen out tag.val =
      poly (L+1) T (fun k => modeEval u b k (lanes e l) i seen out tag R) := by
  let F := fun k m d => if paid seen d then
    portion m (natCode u b k (lanes e l) m false d R)
      (natCode u b k (lanes e l) m true d R) (fun v => if v=tag.val then 1 else 0) else 0
  let V := fun k => ∑ w : Mask, if pending w=out then F k (needMask i w) w else 0
  have hv (k : ℕ) : modeEval u b k (lanes e l) i seen out tag R = V k := by
    simp only [modeEval,V,F,ite_and]
  simp only [hv,V,splitPending]
  simp only [modeMatrix,modeQuoteEq,poly,trio,F,add_mul,sum_add_distrib]
  rfl

theorem modeMatrixRead (k : ℕ) (hk : k≤L) (p : 1≤R) (t : R^(L+e+l+1)≤T)
    (h : ∀ j,j≤L → modeEval u b j (lanes e l) i seen out tag 1<R) :
    unpack T (modeMatrix u b e l R T L i seen out tag.val) k =
      modeEval u b k (lanes e l) i seen out tag R := by
  rw [modeMatrixEq]
  refine extract T ((show 0<R^(L+e+l+1) by positivity).trans_le t) (L+1) _ ?_ k (by omega)
  intro j hj
  have y := h j (Nat.le_of_lt_succ hj)
  rw [←modePoly] at y ⊢
  have z := polyDigits _ _ _ y
  apply z.trans_le
  exact (Nat.pow_le_pow_right p (by simp only [populationSize,lanes,if_true,Bool.false_eq_true,if_false]; omega)).trans t

#print axioms modeMatrixRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
