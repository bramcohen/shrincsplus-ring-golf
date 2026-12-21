import Uniform2754ChainRepairGapOriginSum
import Alias29ContactsPairBareSlots
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}

open _root_.Alias29.Alphabet

def originLinear (k a : ℕ) : ℤ :=
  let x := digit (_root_.Alias29.Alphabet.word _root_.Alias29.Alphabet.top a) 0
  let y := digit (_root_.Alias29.Alphabet.word _root_.Alias29.Alphabet.top a) 1
  ((2040 + 4 * cnt 0 8 y 8 8 : ℕ) ^ k : ℤ) - ((4 * cnt 0 x y 8 8 : ℕ) ^ k : ℤ)

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => isum f n + f n


def linearMask (v : Bool) : Masks.Mask := fun i => if i = 0 then v else true

theorem linearSigns (f : Masks.Mask → ℤ) :
    ∑ z : Masks.Mask, orientInt (fixedMask 1 ∅) z * f z =
      f (linearMask false) - f (linearMask true) := by
  have ne : linearMask false ≠ linearMask true := by
    intro h
    exact Bool.false_ne_true (congrFun h 0)
  let S : Finset Masks.Mask := {linearMask false, linearMask true}
  rw [← sum_subset (subset_univ S) (fun z _ hz => ?_)]
  · dsimp only [S]
    rw [sum_pair ne]
    have pos : orientInt (fixedMask 1 ∅) (linearMask false) = 1 := by
      simp [orientInt, Fin.prod_univ_succ, fixedMask, linearMask]
    have neg : orientInt (fixedMask 1 ∅) (linearMask true) = -1 := by
      simp [orientInt, Fin.prod_univ_succ, fixedMask, linearMask]
    rw [pos,neg,one_mul,neg_one_mul,sub_eq_add_neg]
  suffices orientInt (fixedMask 1 ∅) z = 0 by rw [this,zero_mul]
  by_contra h
  have eq : z = linearMask (z 0) := by
    funext i
    by_cases hi : i = 0
    · subst i; rfl
    have mem : i ∈ fixedMask 1 ∅ := by
      have : 1 ≤ i.val := by omega
      simp [fixedMask,this]
    have hit : z i = true := by
      by_contra hn
      apply h
      exact prod_eq_zero (mem_univ i) (by simp [mem,hn])
    simp [linearMask,hi,hit]
  apply hz
  rw [eq]
  cases z 0 <;> simp [S]

theorem linearCount (a : Fin (radix 0)) (v : Bool) :
    rootNumerator 1 a (linearMask v) =
      (if v then 0 else 2040) +
      4 * cnt 0 (if v then Paths.vec 0 a 0 else 8) (Paths.vec 0 a 1) 8 8 := by
  let t := testRank 0 a (fun i => decide (i.val ≤ 1) && linearMask v i)
  have h : ∀ i, t i ≤ cap 0 + 1 := testBound _ _ _
  have x : ¬ cap 0 + 1 ≤ Paths.vec 0 a 0 := Nat.not_le.mpr (Nat.lt_succ_of_le (Paths.bounded 0 a 0))
  have y : ¬ cap 0 + 1 ≤ Paths.vec 0 a 1 := Nat.not_le.mpr (Nat.lt_succ_of_le (Paths.bounded 0 a 1))
  change 8 * oneCount 0 (.plain (.initial 0)) t +
    (4 * oneCount 0 (.plain (.initial 1)) t +
    (0 * oneCount 0 (.plain (.initial 2)) t +
    (0 * oneCount 0 (.plain (.initial 3)) t +
    (4 * oneCount 0 (.plain (.initial 4)) t + 0)))) = _
  simp only [zero_mul,zero_add,add_zero,oneFast 0 t h]
  change 8 * (if readily 0 t 0 then spanCount 0 t 0 0 else 0) +
    (4 * (if readily 0 t 1 then spanCount 0 t 0 1 else 0) +
     4 * (if readily 0 t 4 then spanCount 0 t 0 4 else 0)) = _
  have base : spanCount 0 t 0 0 = 255 := by
    exact RapidRank.rankBase 0
  have last : spanCount 0 t 0 4 =
      cnt 0 (if v then Paths.vec 0 a 0 else 8) (Paths.vec 0 a 1) 8 8 := by
    cases v <;> rfl
  rw [base,last]
  cases v <;> simp [readily,t,testRank,linearMask,x,y]

theorem isum_range (f : ℕ → ℤ) (n : ℕ) :
    ∑ a ∈ range n, f a = isum f n := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [sum_range_succ,ih,isum]

theorem originSum_one (k : ℕ) : originSum 1 k = isum (originLinear k) 255 := by
  rw [← isum_range, ← Fin.sum_univ_eq_sum_range]
  unfold originSum
  refine sum_congr rfl ?_
  intro a _
  rw [linearSigns (fun z => (rootNumerator 1 a z : ℤ)^k),linearCount,linearCount]
  simp only [Bool.false_eq_true, ↓reduceIte,zero_add]
  rfl

#print axioms originSum_one
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
