import Uniform2754ChainWarmProofTraceCore
import Uniform2754ChainWarmProofColumn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 150000
set_option maxRecDepth 1000
open Polynomial _root_.Uniform2754.ChainRimPack

namespace Narrow
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
open _root_.Uniform2754.ChainRimPack
namespace Carry

open WarmCore

def toBook (P : Catalogue) : Book := fun j => ⟨(P j).rows,(P j).freq,(P j).size⟩
abbrev base := _root_.Uniform2754.ChainRimPack.scale
def cap := 2025*620000^28

noncomputable def part (p : Bucket) (k m t : ℕ) : ℕ[X] :=
  ∑ i : Fin p.size, let r := asLines p.rows i
    C (extractBin p.freq i) * (r.left.poly^k * r.mid.poly^m * r.right.poly^t)

theorem partEval (p : Bucket) (k m t : ℕ) :
    (part p k m t).eval base = narrow p k m t := by
  unfold part narrow Narrow.term
  rw [rangeFold]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,Linear.digits_eq]

theorem lineEq (x i : ℕ) :
    WarmCore.line x i = (Linear.mk (WarmCore.coeff x i) (WarmCore.coeff x (i+1))).digits := by
  exact congrArg (fun a => WarmCore.coeff x i + a) (Nat.shiftLeft_eq (WarmCore.coeff x (i+1)) 560)

theorem tripleEq (r n : ℕ) :
    let x := r >>> (120*n)
    asLines r n = ⟨⟨WarmCore.coeff x 0,WarmCore.coeff x 1⟩,
        ⟨WarmCore.coeff x 2,WarmCore.coeff x 3⟩,⟨WarmCore.coeff x 4,WarmCore.coeff x 5⟩⟩ := by
  simp only [asLines,WarmCore.coeff,show (2:ℕ)^20=1048576 by decide]

theorem termEq (r f n k m t : ℕ) :
    WarmCore.term r f n k m t = extractBin f n * Narrow.term (asLines r n) k m t := by
  rw [tripleEq]
  simp only [WarmCore.term,lineEq,Narrow.term,extractBin,
    show (2:ℕ)+1=3 by decide,show (4:ℕ)+1=5 by decide,show (0:ℕ)+1=1 by decide]

theorem totalEq (r f k m t n : ℕ) :
    WarmCore.total r f k m t n = narrow ⟨n,0,r,f⟩ k m t := by
  change WarmCore.total r f k m t n = (List.range n).foldl (fun a j => a + extractBin f j * Narrow.term (asLines r j) k m t) 0
  induction n with
  | zero => rfl
  | succ n h =>
    rw [WarmCore.total,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,h,termEq]

theorem partBound (p : Bucket) (k m t : ℕ) (h : k+m+t≤28) (ok : admissible p) :
    (part p k m t).eval 1 ≤ cap := by
  simp only [part,eval_finsetSum,eval_mul,eval_C,eval_pow,Linear.poly,eval_add,eval_X,mul_one]
  refine le_trans (sum_le_sum (g:=fun i => extractBin p.freq i.val * 620000^28) ?_) ?_
  · intro i _
    have f := ok.1 i
    unfold _root_.Uniform2754.ChainRimPack.Row.size at f
    apply Nat.mul_le_mul_left
    refine le_trans (b:=620000^k*620000^m*620000^t) ?_ ?_
    · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) h
  rw [←sum_mul]
  exact Nat.mul_le_mul_right _ ok.2

noncomputable def group (P : Catalogue) (k m t : ℕ) (i : Fin 16) (z : ℤ) : ℕ[X] :=
  ∑ j, if mixSign i j=z then part (P j) k m t else 0

theorem groupBound (P : Catalogue) (k m t : ℕ) (i : Fin 16) (z : ℤ)
    (h : k+m+t≤28) (ok : ∀ j, admissible (P j)) :
    (group P k m t i z).eval 1 ≤ 16*cap := by
  rw [group,eval_finsetSum]
  refine le_trans (sum_le_sum (g:=fun _ => cap) ?_) (by simp)
  intro j _
  split
  · exact partBound _ _ _ _ h (ok _)
  simp

theorem groupEval (P : Catalogue) (k m t : ℕ) (i : Fin 16) (z : ℤ) :
    (group P k m t i z).eval base = WarmCore.mass (toBook P) k m t i z := by
  rw [group,eval_finsetSum,WarmCore.mass,←List.sum_toFinset _ (List.nodup_finRange 16)]
  rw [List.toFinset_finRange]
  apply sum_congr rfl
  intro j _
  change eval base (if mixSign i j = z then part (P j) k m t else 0) =
    if mixSign i j = z then WarmCore.total (P j).rows (P j).freq k m t (P j).size else 0
  split
  · rw [partEval,totalEq]
    rfl
  rw [eval_zero]

theorem groupPlus (P Q : Catalogue) (k m t : ℕ) (i : Fin 16) (z w : ℤ)
    (h : k+m+t≤28) (ok : ∀ j, admissible (P j)) (oq : ∀ j, admissible (Q j)) (j : ℕ) :
    digit (WarmCore.mass (toBook P) k m t i z + WarmCore.mass (toBook Q) k m t i w) j =
    (group P k m t i z).coeff j + (group Q k m t i w).coeff j := by
  rw [←groupEval,←groupEval,←eval_add,←coeff_add]
  change wordLimb _ _ = _
  rw [wordEq]
  apply polynomial_limb
  rw [eval_add]
  exact lt_of_le_of_lt (add_le_add (groupBound _ _ _ _ _ _ h ok) (groupBound _ _ _ _ _ _ h oq))
    (by unfold cap _root_.Uniform2754.ChainRimPack.scale;decide +kernel)
#print axioms groupPlus

theorem groupOne (P : Catalogue) (k m t : ℕ) (i : Fin 16) (z : ℤ)
    (h : k+m+t≤28) (ok : ∀ j, admissible (P j)) (j : ℕ) :
    digit (WarmCore.mass (toBook P) k m t i z) j = (group P k m t i z).coeff j := by
  rw [←groupEval]
  change wordLimb _ _ = _
  rw [wordEq]
  apply polynomial_limb
  exact lt_of_le_of_lt (groupBound _ _ _ _ _ _ h ok)
    (by unfold cap _root_.Uniform2754.ChainRimPack.scale;decide +kernel)

theorem proj (P : Catalogue) (k m t : ℕ) (i : Fin 16)
    (h : k+m+t≤28) (ok : ∀ j, admissible (P j)) (j q : ℕ) :
    smallNumerator P q k m t j i =
    (((group P k m t i 1).coeff j:ℤ) - ((group P k m t i (-1)).coeff j:ℤ)) *
      ((q.choose t * (q-t).choose m:ℕ):ℤ) := by
  unfold smallNumerator group
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,
    finsetSum_coeff,finsetSum_coeff,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro x _
  have e : wordLimb (narrow (P x) k m t) j = (part (P x) k m t).coeff j := by
    rw [←partEval,wordEq]
    apply polynomial_limb
    exact lt_of_le_of_lt (partBound _ _ _ _ h (ok x))
      (by unfold cap _root_.Uniform2754.ChainRimPack.scale;decide +kernel)
  have s : ∀ a b, mixSign a b = 1 ∨ mixSign a b = -1 ∨ mixSign a b = 0 := by decide +kernel
  rcases s i x with a|a|a <;> simp [e,a]
#print axioms proj
