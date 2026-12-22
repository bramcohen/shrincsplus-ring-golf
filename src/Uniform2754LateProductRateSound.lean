import Uniform2754LateProductRateTest
import Uniform2754LateProductRateBoxEq
import Uniform2754LateProductRateFoldRead
import Uniform2754LateProductRateTransfer

/-! The finite column checks imply the fixed-matrix identity. -/
namespace Uniform2754.LateProduct.Fast.Box
open Alias29 PairLite
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

private theorem absent {u b e : ℕ} (h : 2 ≤ starts u b) (he : e ≠ 0)
    (l : ℕ) (i o : Bool) (t : ℕ) :
    Raw.matrix u b e l Fold.R Fold.B (28-(e+l)) i o t = 0 := by
  have a : decide (0 < starts u b) = true := decide_eq_true (by omega)
  have c : decide (1 < starts u b) = true := decide_eq_true h
  let n := fun x : Bool => if x then l else e
  have free (m : Mask) (v : Bool) : freeAt u b 0 n v Fold.R m = 0 := by
    cases hi : m 0 <;> cases hj : m 1 <;>
      simp [freeAt, calcTerm, n, roleCount, hi, hj, a, c, reserve, factorAt, power, he]
  have g (v : Bool) (m d : Mask) : gathered u b n v Fold.R Fold.B (28-(e+l)) m d = 0 := by
    rw [gathered, if_pos (free m v)]
  have q (x y z : Bool) : Raw.quoted u b n Fold.R Fold.B (28-(e+l)) i x y z o t = 0 := by
    simp [Raw.quoted, g]
  unfold Raw.matrix
  unfold n at q
  simp only [q, add_zero]

theorem sound {u b e l t : ℕ} {i o : Bool} (col : Column u b e i) (hb : b < 8)
    (hz : b = 0 → e+l = 0) (h : e+l ≤ 28) (ht : t < 3) :
    cache u b e l i o t = fixedRate u b e l i o t := by
  have ok : test u b e i t = true := by
    have hp := col.plain
    rw [Bool.and_eq_true] at hp
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl | rfl | rfl
    · exact hp.1
    · exact hp.2
    · exact col.reserved
  have hl : l ∈ List.range (if b=0 then 1 else 29-e) :=
    List.mem_range.mpr (by split <;> omega)
  unfold test at ok
  rw [Bool.and_eq_true] at ok
  have row : (List.range (if b=0 then 1 else 29-e)).all (fun j =>
      decide (cache u b e j i o t = (2^544, result u b e j i o t))) = true := by
    cases o
    · exact ok.1
    · exact ok.2
  rw [of_decide_eq_true (List.all_eq_true.mp row l hl), fixedRate]
  congr 1
  unfold result
  split
  · rename_i h
    exact (absent h.1 h.2 l i o t).symm
  exact (eval_eq u b e l i o t).trans (Fold.eval_eq hb h ht)

theorem certified (top : Column 64 0 0 false) (all : ∀ {e}, e ≤ 28 → Checked e) :
    FixedMatrices := by
  intro u b e l t i o active h ht
  refine sound ?_ (by rcases active with h|h|h <;> omega)
    (by rcases active with h|h|h <;> omega) h ht
  have col := all (show e ≤ 28 by omega)
  rcases active with ⟨rfl,rfl,rfl,hz⟩ | ⟨hu,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show e = 0 by omega]
    exact top
  · rcases hu with rfl | rfl | rfl
    · exact col.a
    · exact col.b
    · exact col.c
  · cases i
    · exact col.d
    · exact col.f

#print axioms certified
end Uniform2754.LateProduct.Fast.Box
