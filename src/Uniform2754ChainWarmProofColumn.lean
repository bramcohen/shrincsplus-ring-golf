import Uniform2754ChainRimBooks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

namespace Narrow
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
open _root_.Uniform2754.ChainRimPack
def term (r : LineTriple) (k m t : ℕ) :=
  r.left.digits^k * r.mid.digits^m * r.right.digits^t

theorem column {A : Type} [Fintype A] (r : A → LineTriple) (w : A → ℕ)
    {q j k m t : ℕ} (fit : ∀ i, (r i).size ≤ 620000)
    (pop : (∑ i,w i) ≤ 2025) (hq : q≤28) (h : k+m+t=q) (hj : j≤q) :
    wordLimb (∑ i,w i * (r i).number q) (j+cell q m t) =
      wordLimb (∑ i,w i * term (r i) k m t) j * (q.choose t * (q-t).choose m) := by
  let F := ∑ i,C (w i) * ((r i).left.poly^k * (r i).mid.poly^m * (r i).right.poly^t)
  have bound : F.eval 1 < _root_.Uniform2754.ChainRimPack.scale := by
    simp only [F,eval_finsetSum,eval_mul,eval_C,eval_pow,Linear.poly,eval_add,eval_X,mul_one]
    apply lt_of_le_of_lt (sum_le_sum (g:=fun i => w i * 620000^28) ?_)
    · rw [←sum_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ pop) (by unfold _root_.Uniform2754.ChainRimPack.scale;decide +kernel)
    intro i _
    have f := fit i
    unfold _root_.Uniform2754.ChainRimPack.Row.size at f
    apply Nat.mul_le_mul_left
    refine le_trans (b:=620000^k*620000^m*620000^t) ?_ ?_
    · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
    rw [←pow_add,←pow_add,h]
    exact Nat.pow_le_pow_right (by decide) hq
  have z := polynomial_limb _ _ bound j
  simp only [F,eval_finsetSum,eval_mul,eval_C,eval_pow,Linear.digits_eq,finsetSum_coeff,coeff_C_mul] at z
  rw [wordEq,wordEq,batch r w fit pop hq h hj]
  unfold term
  rw [z]

def narrow (p : Bucket) (k m t : ℕ) :=
  (List.range p.size).foldl (fun a j => a + extractBin p.freq j * term (asLines p.rows j) k m t) 0

def admissible (p : Bucket) :=
  (∀ i : Fin p.size,(asLines p.rows i).size ≤ 620000) ∧
    (∑ i : Fin p.size, extractBin p.freq i) ≤ 2025

theorem bucketColumn (p : Bucket) {q j k m t : ℕ} (ok : admissible p)
    (hq : q≤28) (h : k+m+t=q) (hj : j≤q) (short : Bool) (hs : short=true → t=0) :
    wordLimb (p.read short q) (j+cell q m t) =
      wordLimb (narrow p k m t) j * (q.choose t * (q-t).choose m) := by
  unfold narrow Bucket.read
  cases short
  · simp only [Bool.false_eq_true,if_false,totalRows,rangeFold]
    exact column (fun i : Fin p.size => asLines p.rows i) (fun i => extractBin p.freq i)
      ok.1 ok.2 hq h hj
  have et := hs rfl
  subst t
  simp only [if_true,shortTotal,rangeFold]
  have small : ∀ i : Fin p.size, (shortRow (asLines p.rows i)).size ≤ 620000 := by
    intro i
    have s := ok.1 i
    simp only [shortRow,_root_.Uniform2754.ChainRimPack.Row.size] at s ⊢
    omega
  rw [column (fun i : Fin p.size => shortRow (asLines p.rows i)) (fun i => extractBin p.freq i)
    small ok.2 hq h hj]
  simp [term,shortRow]
#print axioms bucketColumn

def smallNumerator (P : Catalogue) (q k m t j : ℕ) (a : Fin 16) :=
  ((List.finRange 16).map fun x => mixSign a x *
    ((wordLimb (narrow (P x) k m t) j * (q.choose t * (q-t).choose m):ℕ):ℤ)).sum

theorem numeratorEq (P : Catalogue) {q j k m t : ℕ} (ok : ∀ x,admissible (P x))
    (hq : q≤28) (h : k+m+t=q) (hj : j≤q) (short : Bool) (hs : short=true → t=0)
    (a : Fin 16) :
    numerator P short q m t j a = smallNumerator P q k m t j a := by
  simp only [numerator,smallNumerator,signedAt,bucketColumn _ (ok _) hq h hj short hs]

#print axioms numeratorEq
