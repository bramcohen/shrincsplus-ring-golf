import Uniform2754ChainPrefixProofShortJoint
import Alias29ContactsPairGatherRead
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

open _root_.Alias29 RapidRank
variable (T L : ℕ) (d : Mask) (neg : Bool)


theorem factorTotal (f : ℕ → ℤ) (v : ℤ) (n : ℕ) :
    FastRows.total (fun x => f x * v) n = FastRows.total f n * v := by
  induction n with
  | zero => simp [FastRows.total]
  | succ n ih => simp only [FastRows.total,ih,add_mul]

def weight (b x y z w : ℕ) := (FastEnd.fastMass b x y z w : ℤ)
def hide (b : ℕ) (f : ℕ → ℤ) := FastRows.total (fun w => if w ≤ cap b then f w else 0) 10
def marg3 (b x y z : ℕ) := hide b (weight b x y z)
def marg2 (b x y : ℕ) := hide b (marg3 b x y)
def marg1 (b x : ℕ) := hide b (marg2 b x)

theorem hideEq (b : ℕ) (f g : ℕ → ℤ) (v : ℤ)
    (h : ∀ w, g w = if w ≤ cap b then v else 0) :
    FastRows.total (fun w => f w * g w) 10 = hide b f * v := by
  rw [hide,←factorTotal]
  simp only [h]
  congr 1
  funext w
  split <;> simp

theorem weighted (b : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℤ) :
    PairLite.totalCost b G =
    FastRows.total (fun x => FastRows.total (fun y => FastRows.total (fun z => FastRows.total (fun w =>
      weight b x y z w * G x y z w) 10) 10) 10) 10 := by
  unfold PairLite.totalCost weight
  have h (c : ℕ) (v : ℤ) : (if c=0 then 0 else (c:ℤ)*v) = (c:ℤ)*v := by
    split <;> simp_all
  simp only [h]

def seenCol (m e : Masks.Mask) (x y z w : ℕ) :=
  colSum b c p R T L neg m (clipWord c e) ![x,y,z,w]

theorem clipCol {s t : Quad} (m e : Masks.Mask) (j : Fin 4) (hj : c<j.val)
    (eq : ∀ a, a≠j → s a=t a) (ht : t j=0) :
    colSum b c p R T L neg m (clipWord c e) s =
      if s j ≤ cap b.val then colSum b c p R T L neg m (clipWord c e) t else 0 := by
  have clip : clipped b c s = clipped b c t := by
    funext a
    unfold clipped
    split
    · exact eq _ (by intro h;subst a;omega)
    rfl
  by_cases h : s j ≤ cap b.val
  · have marks : markSlot b.val s = markSlot b.val t := by
      funext a
      by_cases ha : a=j
      · simp [markSlot,ha,h,ht]
      simp only [markSlot,eq a ha]
    have e0 : costAt b c 0 p R m (clipWord c e) neg s =
        costAt b c 0 p R m (clipWord c e) neg t := by unfold costAt;rw [marks,clip]
    rw [if_pos h,colSum,colSum,e0,clip]
  have zero : signProduct (clipWord c e) (markSlot b.val s) = 0 := by
    have unit : clipWord c e j = true := by simp [clipWord,Nat.le_of_lt hj]
    have off : markSlot b.val s j = false := by simp [markSlot,h]
    have vanish : signAxis (clipWord c e j) (markSlot b.val s j) = 0 := by rw [unit,off];rfl
    have hj4 : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hj4 with a|a|a|a <;> subst j <;> simp only [signProduct,vanish,mul_zero,zero_mul]
  simp [colSum,costAt,h,zero,sideWeight]

variable (m e : Masks.Mask)

theorem reduce3 (hc : c<3) (x y z : ℕ) :
    FastRows.total (fun w => weight b.val x y z w * seenCol b c p R T L neg m e x y z w) 10 =
       marg3 b.val x y z * seenCol b c p R T L neg m e x y z 0 := by
  apply hideEq
  intro w
  unfold seenCol
  exact clipCol b c p R T L neg (s:=![x,y,z,w]) (t:=![x,y,z,0]) m e 3 hc
    (fun a ha => by fin_cases a <;> first | rfl | exact False.elim (ha rfl)) rfl

theorem reduce2 (hc : c<2) (x y : ℕ) :
    FastRows.total (fun z => marg3 b.val x y z * seenCol b c p R T L neg m e x y z 0) 10 =
       marg2 b.val x y * seenCol b c p R T L neg m e x y 0 0 := by
  apply hideEq
  intro z
  unfold seenCol
  exact clipCol b c p R T L neg (s:=![x,y,z,0]) (t:=![x,y,0,0]) m e 2 hc
    (fun a ha => by fin_cases a <;> first | rfl | exact False.elim (ha rfl)) rfl

theorem reduce1 (hc : c<1) (x : ℕ) :
    FastRows.total (fun y => marg2 b.val x y * seenCol b c p R T L neg m e x y 0 0) 10 =
       marg1 b.val x * seenCol b c p R T L neg m e x 0 0 0 := by
  apply hideEq
  intro y
  unfold seenCol
  exact clipCol b c p R T L neg (s:=![x,y,0,0]) (t:=![x,0,0,0]) m e 1 hc
    (fun a ha => by fin_cases a <;> first | rfl | exact False.elim (ha rfl)) rfl

def shortTotal :=
  if c=0 then FastRows.total (fun x => marg1 b.val x * seenCol b c p R T L neg m e x 0 0 0) 10
  else if c=1 then FastRows.total (fun x => FastRows.total (fun y =>
    marg2 b.val x y * seenCol b c p R T L neg m e x y 0 0) 10) 10
  else if c=2 then FastRows.total (fun x => FastRows.total (fun y => FastRows.total (fun z =>
    marg3 b.val x y z * seenCol b c p R T L neg m e x y z 0) 10) 10) 10
  else PairLite.totalCost b.val (seenCol b c p R T L neg m e)

theorem shortTotalEq :
    jointWord b c p R T L neg m (clipWord c e) = (shortTotal b c p R T L neg m e).toNat := by
  unfold jointWord
  change (PairLite.totalCost b.val (seenCol b c p R T L neg m e)).toNat = _
  unfold shortTotal
  split
  · rw [weighted]
    simp only [reduce3 b c p R T L neg m e (by omega),
      reduce2 b c p R T L neg m e (by omega),reduce1 b c p R T L neg m e (by omega)]
  split
  · rw [weighted]
    simp only [reduce3 b c p R T L neg m e (by omega),reduce2 b c p R T L neg m e (by omega)]
  split
  · rw [weighted]
    simp only [reduce3 b c p R T L neg m e (by omega)]
  rfl

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

open _root_.Alias29 RapidRank
variable (T L : ℕ) (d : Mask) (neg : Bool)



def fastBatch (i flag : Bool) :=
  trio (fun a x r =>
    let m : Masks.Mask := ![i,a,x,r]
    let d : Masks.Mask := ![a,x,r,false]
    if flagWord m = flag ∧ fitWord c d then (shortTotal b c p R T L neg m d).toNat else 0)

theorem fastBatchEq (i flag : Bool) :
    batchSum b c p R T L i flag neg = fastBatch b c p R T L neg i flag := by
  simp only [batchSum,batchTerm,shortTotalEq,fastBatch]

variable (e l : ℕ) (i flag : Bool)
def fastBase :=
  fastBatch b c (fun j => if j then l else e) 1 1 L neg i flag + 1

def fastStorage :=
  let X := fastBase b c L neg e l i flag
  fastBatch b c (fun j => if j then l else e) X (X^(L+e+l+1)) L neg i flag

theorem fastStoreEq :
    (baseAt b c L neg e l i flag,storage b c L neg e l i flag) =
    (fastBase b c L neg e l i flag,fastStorage b c L neg e l i flag) := by
  simp only [baseAt,storage,fastBatchEq,fastBase,fastStorage]

end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
