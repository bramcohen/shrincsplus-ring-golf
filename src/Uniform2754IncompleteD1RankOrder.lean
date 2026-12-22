import Uniform2754LatePrefixRankBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem maskUnion {xs ys : List ℕ} (h : xs.Perm ys) (v : ℕ) :
    xs.foldl (· ||| ·) v = ys.foldl (· ||| ·) v := by
  induction h generalizing v with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap a b l =>
    simp only [List.foldl_cons,Nat.or_assoc]
    rw [Nat.or_comm b a]
  | trans _ _ h₁ h₂ => exact (h₁ _).trans (h₂ _)

theorem rankPermutation {xs ys : List ℕ} (h : xs.Perm ys) (b fail : ℕ) :
    rankCount b fail xs = rankCount b fail ys := by
  unfold rankCount
  dsimp only
  rw [maskUnion h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  congr 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  exact (h.map _).prod_eq

theorem rankSorted (t : ℕ) (last : Bool) (xs : List ℕ) :
    rankPrice t last xs.mergeSort = rankPrice t last xs := by
  have h : xs.mergeSort.Perm xs := List.mergeSort_perm _ _
  unfold rankPrice
  dsimp only
  rw [rankPermutation h,h.length_eq]
  have e : xs.mergeSort.isEmpty = xs.isEmpty := by
    cases xs with
    | nil => rw [List.mergeSort_nil]
    | cons a l =>
      cases eq : (a::l).mergeSort with
      | nil => rw [eq] at h; simp at h
      | cons => rfl
  rw [e]

theorem rankAtBlock {b : ℕ} (lo : 2 ≤ b) (hi : b < 8) (fail : ℕ) (xs : List ℕ) :
    rankCount b fail xs = rankCount 2 fail xs := by
  have w : wordCount b = wordCount 2 := by simp [wordCount,hi,show ¬ b < 2 by omega]
  have a : alphabet b = alphabet 2 := by
    simp [alphabet,hi,show b ≠ 0 by omega,show b ≠ 1 by omega]
  simp only [rankCount,below,choices,w,a]

theorem rankMiddle {t : ℕ} (lo : 8 ≤ t) (hi : t < 32) (last : Bool) (xs : List ℕ) :
    rankPrice t last xs = rankPrice (8+t%4) last xs := by
  have w : wordCount (t/4) = wordCount 2 := by
    simp [wordCount,show ¬ t/4 < 2 by omega,show t/4 < 8 by omega]
  unfold rankPrice
  dsimp only
  rw [show (8+t%4)/4 = 2 by omega,show (8+t%4)%4 = t%4 by omega,
    rankAtBlock (b:=t/4) (by omega) (by omega),w]

#print axioms rankMiddle
#print axioms rankSorted
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
