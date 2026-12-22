import Uniform2754OrderedGapShortTerminal
import Uniform2754OrderedGapMoments
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
open Contacts Paths Batch Finset Prefix.Mixed Prefix.Mixed.Ending _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000

variable (b : ℕ) (s : Quad) (h : ∀ i, s i ≤ cap b+1)
include h

theorem span_le (i j : ℕ) : spanCount b s i j ≤ radix b := by
  have e (a : Fin 4) : Paired.selected b s i j a ≤ cap b+1 := by
    unfold Paired.selected
    split
    · exact h a
    exact le_rfl
  rw [spanCount,cnt_eq _ _ e,exactCount _ _ e,admitted]
  exact (card_filter_le _ _).trans (by simp)

theorem exit_le (i j : ℕ) : exitSpan b s i j ≤ 2^(3-j+i)*radix b := by
  unfold exitSpan
  split
  · exact Nat.mul_le_mul_left _ (span_le b s h i j)
  exact Nat.zero_le _

theorem close_le (i : ℕ) : closeSpan b s 1 i ≤ 2^i*radix b := by
  rw [closeSpan,mul_one]
  exact Nat.mul_le_mul_left _ (span_le b s h i 4)

theorem center_le : centerDigits b s 1 ≤ 16*radix b := by
  unfold centerDigits
  have e := exit_le b s h 0
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (e 0) (e 1)) (e 2)) (e 3)) (close_le b s h 0)) ?_
  norm_num;omega

theorem slot_le (i : Fin 4) : offAmount b false s 1 i ≤ 64*radix b := by
  have v : feeVisitor b s i ≤ 16*radix b := by unfold feeVisitor;split <;> simp
  have a : feeSender b false s i ≤ 32*radix b :=
    Nat.mul_le_mul_left _ (span_le b s h _ _)
  let wt := fun j : ℕ => if j=4 then 2^(i.val+1) else 2^(3-j+(i.val+1))
  have w : ((after i).map wt).sum = (16:ℕ) := by
    unfold wt
    fin_cases i <;> decide
  have e (j : ℕ) : feeJoin b s 1 i j ≤ wt j * radix b := by
    unfold wt feeJoin
    split
    · exact close_le b s h _
    exact exit_le b s h _ _
  have bound (l : List ℕ) : (l.map (feeJoin b s 1 i)).sum ≤ (l.map wt).sum * radix b := by
    induction l with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add (e j) ih
  have z := bound (after i)
  rw [w] at z
  unfold offAmount
  omega

def factor (a : Bool) : ℕ := if a then 5 else 16

def jobs (a : Bool) : ℕ := if a then 2 else 0

def band (n : ℕ) (a d : Bool) :=
  n.descFactorial (jobs a+jobs d) * factor a * factor d

omit h in
theorem band_le (n : ℕ) (hn : n ≤ 24) :
    (∑ a : Bool, ∑ d : Bool, band n a d) ≤ 256*2^n := by
  have e : ∀ j : Fin 25, band j.val true true + band j.val true false +
      (band j.val false true + band j.val false false) ≤ 256*2^j.val := by decide +kernel
  simpa only [Fintype.sum_bool] using e ⟨n,by omega⟩

theorem ask_le (u : ℕ) (m : Masks.Mask) (i : Fin 4) :
    16 * Paired.ask u b false s 1 m i ≤ 2 * factor (m i) * (128*radix b)^jobs (m i) := by
  unfold Paired.ask jobs factor
  split
  · split
    · exact Nat.zero_le _
    have e := slot_le b s h i
    refine le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (Nat.add_le_add (le_refl _) e))) ?_
    exact le_of_eq (by ring)
  exact le_rfl
#print axioms ask_le
#print axioms band_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
