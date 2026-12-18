import Alias29ContactsPairGatherRead
import Uniform2754ChainPrefixProofCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

def lineItem (m : Mask) (P T : ℕ) (a : Fin 3) :=
  if m.Nonempty then (if a=2 then P else 0)
  else if a=0 then 4*T else if a=1 then 2*(P-T) else 0

def channel (u b k : ℕ) (n : Bool → ℕ) (i out : Bool) (s : ℕ) (a : Fin 3) :=
  ∑ d : Mask, if pending d=out then
    lineItem (needMask i d) (unitCoeff u b k n (needMask i d) false d s)
      (unitCoeff u b k n (needMask i d) true d s) a else 0

section
theorem linePoly (L R : ℕ) (m : Mask) (P T : ℕ → ℕ) (a : Fin 3)
    (h : ∀ i, i<L → T i ≤ P i) :
    poly L R (fun s => lineItem m (P s) (T s) a) = lineItem m (poly L R P) (poly L R T) a := by
  unfold poly lineItem
  split_ifs <;> simp only [zero_mul,sum_const_zero,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  simp only [Nat.sub_mul]
  rw [←sum_tsub_distrib]
  exact fun i hi => Nat.mul_le_mul_right _ (h i (mem_range.mp hi))

variable (u b k : ℕ) (n : Bool → ℕ) (i out : Bool) (a : Fin 3)
def channelEval (R : ℕ) :=
  ∑ d : Mask, if pending d=out then
    lineItem (needMask i d) (natCode u b k n (needMask i d) false d R)
      (natCode u b k n (needMask i d) true d R) a else 0

theorem channelPoly (R : ℕ) :
    poly (populationSize k n+1) R (fun s => channel u b k n i out s a) =
      channelEval u b k n i out a R := by
  simp only [channel,poly,channelEval,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  split
  · rename_i h
    exact (linePoly _ _ _ _ _ a (thinSmaller u b k n (needMask i d) d)).trans
      (by rw [polyUnit,polyUnit])
  rename_i h
  simp
theorem readChannel (R s : ℕ) (h : channelEval u b k n i out a 1<R)
    (hs : s<populationSize k n+1) :
    unpack R (channelEval u b k n i out a R) s = channel u b k n i out s a := by
  rw [←channelPoly] at h ⊢
  exact polyExtract h hs

end
def simpleLine (m : Masks.Mask) (P T : ℕ) (a : Fin 3) :=
  if m 0 || m 1 || m 2 || m 3 then (if a=2 then P else 0)
  else if a=0 then 4*T else if a=1 then 2*(P-T) else 0

theorem simpleLineEq (m : Masks.Mask) (P T : ℕ) (a : Fin 3) :
    lineItem (fromBits m) P T a = simpleLine m P T a := by
  have y : (fromBits m).Nonempty ↔ (m 0 || m 1 || m 2 || m 3)=true := by
    simp [fromBits,masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  simp only [simpleLine,lineItem,y]

def quoted (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i a c r out : Bool) (tag : Nat) :=
  let m : Masks.Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : Masks.Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  let g := fun v => PairLite.gathered u b n v R T L m d
  if i || a || c || r then (if tag=2 then g false else 0)
  else if tag=0 then 4*g true else if tag=1 then 2*(g false-g true) else 0

def matrix (u b e l : Nat) (R T L : Nat) (i out : Bool) (tag : Nat) :=
  let n := fun a => if a then l else e
  let f := fun a c r => quoted u b n R T L i a c r out tag
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

section
variable (u b : ℕ) (n : Bool → ℕ) (R T L : ℕ)
theorem quoteEq (i a c r out : Bool) (tag : Fin 3) :
    quoted u b n R T L i a c r out tag.val =
      poly (L+1) T (fun k => lineItem (fromBits ![i,a,c,r])
        (natCode u b k n (fromBits ![i,a,c,r]) false (fromBits ![a,c,r,out]) R)
        (natCode u b k n (fromBits ![i,a,c,r]) true (fromBits ![a,c,r,out]) R) tag) := by
  rw [linePoly _ _ _ _ _ _ (fun j _ => thinCode u b j n R _ _),simpleLineEq,
    ←gatheredBits,←gatheredBits]
  have f (p q s t : Bool) : (fun j : Fin 4 =>
      if j.val=0 then p else if j.val=1 then q else if j.val=2 then s else t) =
      (![p,q,s,t]:Masks.Mask) := by funext j;fin_cases j <;> rfl
  simp only [quoted,f,simpleLine]
  fin_cases tag <;> rfl

end
variable (u b e l R T L : ℕ) (i out : Bool) (tag : Fin 3)
theorem matrixEq :
    matrix u b e l R T L i out tag.val =
      poly (L+1) T (fun k => channelEval u b k (lanes e l) i out tag R) := by
  let F := fun k m d => lineItem m (natCode u b k (lanes e l) m false d R)
    (natCode u b k (lanes e l) m true d R) tag
  let V := fun k => ∑ w : Mask, if pending w=out then F k (needMask i w) w else 0
  change _ = poly _ _ V
  simp only [V,splitPending]
  simp only [matrix,quoteEq,poly,trio,F,add_mul,sum_add_distrib]
  rfl

theorem matrixRead (k : ℕ) (hk : k≤L) (p : 1≤R) (t : R^(L+e+l+1)≤T)
    (h : ∀ j,j≤L → channelEval u b j (lanes e l) i out tag 1<R) :
    unpack T (matrix u b e l R T L i out tag.val) k =
      channelEval u b k (lanes e l) i out tag R := by
  rw [matrixEq]
  refine extract T ((show 0<R^(L+e+l+1) by positivity).trans_le t) (L+1) _ ?_ k (by omega)
  intro j hj
  have y := h j (Nat.le_of_lt_succ hj)
  rw [←channelPoly] at y ⊢
  have z := polyDigits _ _ _ y
  apply z.trans_le
  exact (Nat.pow_le_pow_right p (by simp only [populationSize,lanes,if_true,Bool.false_eq_true,if_false]; omega)).trans t

#print axioms matrixRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
