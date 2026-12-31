import SourceWideEmit2752

/-! SourceLean2752.md, Wide Walk rows without basis emissions. -/
namespace RetainPacked2752.WideRow
open Finset RetainBatch2752
open Products (add_eq)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 16000

def rowWord (u b k n : ℕ) (i j : Bool) (e : ℕ) : Words :=
  fun h t => if n ≤ 5 then cacheLane u b k e (n-e) i j h t
    else matrix true u b e (n-e) i j h t.val * stretch b k

theorem basis_sum (f : ℕ → ℕ) (n e : ℕ) (he : e ≤ n) :
    add (fun a => pay (basis e a) (f a)) (n+1) = f e := by
  rw [add_eq, Finset.sum_eq_single_of_mem e (mem_range.mpr (by omega))]
  · simp [basis, pay]
  · intro a _ ha
    simp [basis, pay, ha]

theorem basis_word (u b k n : ℕ) (i j : Bool) (e : ℕ) (he : e ≤ n) :
    rowWord u b k n i j e = cachedBill u b k n i j (basis e) := by
  funext h t
  unfold rowWord cachedBill
  split
  · exact (basis_sum (fun a => cacheLane u b k a (n-a) i j h t) n e he).symm
  · exact congrArg (fun x => x * stretch b k)
      (basis_sum (fun a => matrix true u b a (n-a) i j h t.val) n e he).symm

def wideVec (u b q : ℕ) (a : Row) (V : Vec) :=
  if a.k+a.x+a.n ≤ q ∧ fitsVec V (2^590) (a.n+1) ≠ true ∧
      fitsVec V (2^1180-1) (a.n+1) ≠ true then
    wideEmit q (a.k+a.n) a.window
      ((den u b)^(q-a.n) * (16*Alias29.FastRows.radix b)^(q-(a.k+a.n)))
      a.n V (rowWord u b a.k a.n a.inc a.seen)
  else cachedVec u b q a V

theorem wideVec_eq (F : Output → ℕ) (u b q : ℕ) (a : Row) (V : Vec) :
    value F (wideVec u b q a V) = value F (cachedVec u b q a V) := by
  unfold wideVec
  split
  next h =>
    rw [wideEmit_eq, cachedVec, if_pos h.1, if_neg h.2.1, if_neg h.2.2, concat_eq, add_eq]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [scale_eq, basis_word _ _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp he))]
    rfl
  next => rfl

#print axioms basis_sum
#print axioms basis_word
#print axioms wideVec_eq
end RetainPacked2752.WideRow
