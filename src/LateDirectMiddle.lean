import LateDirectDiagonal
import LateDirectBankPool

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Middle
open Finset Sparse Numeric.Diagonal _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def mask (c : ℕ) (H : ℕ → ℕ → ℕ) (e l : ℕ) :=
  if e+l < c then H e l else 0

theorem mask_eq (u b n k c : ℕ) (L : List Packed.Pair) (H : ℕ → ℕ → ℕ) :
    triangle u b n k L (n+1) (mask c H) = triangle u b n k L c H := by
  rw [triangle_eq, triangle_eq]
  symm
  rw [← leftCut]
  simp only [Packed.branch, grade, compact, min_self]
  rfl

theorem range_le {u b n k a c : ℕ} (hu : Width u) {L : List Packed.Pair}
    (len : L.length ≤ n) (H F : ℕ → ℕ → ℕ) (G : ℕ → ℕ)
    (fine : ∀ e l, e+l < a → H e l ≤ F e l)
    (mid : ∀ d, a ≤ d → d < c → Numeric.Diagonal.blend H d ≤ G d) :
    triangle u b n k L c H ≤ triangle u b n k L a F +
      suffix u b n k L a (fun d => if d < c then G d else 0) := by
  have ok (d : ℕ) (_ : d ≤ n) (h : a ≤ d) :
      Numeric.Diagonal.blend (mask c H) d ≤ if d < c then G d else 0 := by
    by_cases dc : d < c
    · rw [if_pos dc]
      refine le_trans ?_ (mid d h dc)
      simp only [Numeric.Diagonal.blend,total_eq]
      refine sum_le_sum fun e he => Nat.mul_le_mul_left _ ?_
      have ed := Nat.le_of_lt_succ (mem_range.mp he)
      rw [mask,Nat.add_sub_of_le ed,if_pos dc]
    rw [if_neg dc,Numeric.Diagonal.blend,total_eq]
    apply le_of_eq
    refine sum_eq_zero fun e he => ?_
    have ed := Nat.le_of_lt_succ (mem_range.mp he)
    rw [mask,Nat.add_sub_of_le ed,if_neg dc,mul_zero]
  rw [←mask_eq]
  refine (cut_le hu len b k a (mask c H) _ ok).trans (Nat.add_le_add ?_ le_rfl)
  simp only [triangle,total_eq,times_eq,Packed.bump]
  refine sum_le_sum fun d hd => Nat.mul_le_mul_left _ (sum_le_sum fun e he =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  have ed := Nat.le_of_lt_succ (mem_range.mp he)
  have da := (lt_min_iff.mp (mem_range.mp hd)).2
  unfold mask
  split
  · exact fine e (d-e) (by omega)
  exact Nat.zero_le _

theorem pooled_bound {T : Bank.Table} {u b k d : ℕ} (hu : Width u) (tests : Lookup.Pooled T) (hb : b ≠ 0)
    (hd : k+d ≤ 28) (i : Bool) (g : ℕ → Gain) (P : Page)
    (cov : ∀ o t s, s ≤ k+d → g d o t s ≤ P.pool o s) :
    Numeric.Diagonal.blend (fun e l => dot u b k e l i (g (e+l))) d ≤
      Lookup.merged T (Bank.index u b) k d i P := by
  refine le_trans ?_ (Lookup.merged_le tests
    (f:=Bank.index u b) (by unfold Bank.index; split_ifs <;> omega)
    (by unfold Bank.index; split_ifs <;> omega) hd i P)
  rw [←Lookup.same_pool hu hd, ←pooledDotEq, Numeric.Diagonal.blend, total_eq]
  refine sum_le_sum fun e he => Nat.mul_le_mul_left _ ?_
  have ed := Nat.le_of_lt_succ (mem_range.mp he)
  have eq : applyPacked (Direct.deck u b) 0 28 k d i (fun o _ s => P.pool o s) e =
      dot u b k e (d-e) i (fun o _ s => P.pool o s) := by
    rw [dot_eq _ _ _ _ _ _ _ (by omega), Nat.add_sub_of_le ed]
  rw [eq, Nat.add_sub_of_le ed]
  simp only [dot, total_eq, times_eq]
  refine sum_le_sum fun s hs => ?_
  have sk := mem_range.mp hs
  have h (o : Bool) (t : ℕ) := Nat.mul_le_mul_left (Direct.rate u b k e (d-e) i o t s)
    (cov o t s (by omega))
  exact Nat.add_le_add (Nat.add_le_add (h true 0) (h false 0))
    (Nat.add_le_add (Nat.add_le_add (h true 1) (h false 1))
      (Nat.add_le_add (h true 2) (h false 2)))

def reset (Q : Page) (j r : ℕ) : Page where
  fine := Q.fine
  pool o s := Q.fine o 1 ⟨s,j-s,0,r,if s < j then 2 else 0,0,0⟩

def count (n age : ℕ) (w : Window) (j : ℕ) :=
  min (n-j) (up4 (w.x + if age = 1 then w.z else w.y))

def grouped (F P : Bank.Table) (u b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) :=
  let L := rates u b n age w
  triangle u b n w.k L (6-w.k) (Lookup.column F u b n Q i age w) +
    suffix u b n w.k L (6-w.k) (fun d => if d < 11-w.k then
      Lookup.merged P (Bank.index u b) w.k d i
        (reset Q (w.k+d) (count n age w (w.k+d))) else 0)

theorem detail_le {F P : Bank.Table} {u b n : ℕ} (hu : Width u) {Q : Page} {i : Bool} {age : ℕ} {w : Window}
    (fine : Lookup.Certified F) (pool : Lookup.Pooled P) (hb : b ≠ 0)
    (len : (rates u b n age w).length ≤ n)
    (tag : ∀ j, 6 ≤ j → j ≤ 10 → ∀ o t s, s ≤ j →
      Q.fine o 1 ⟨s,j-s,0,count n age w j,Badges.raise t,0,0⟩ ≤
        (reset Q j (count n age w j)).pool o s) :
    Numeric.detail u b n Q i age w ≤ grouped F P u b n Q i age w := by
  simp only [Numeric.detail, cut, if_neg hb, grouped]
  let G := fun d => Lookup.merged P (Bank.index u b) w.k d i
    (reset Q (w.k+d) (count n age w (w.k+d)))
  refine range_le (a:=6-w.k) hu len _ _ G (fun e l _ =>
    Lookup.column_le fine hu b n Q i age w e l) ?_
  intro d ha hc
  refine pooled_bound hu pool hb (by omega : w.k+d ≤ 28) i
    (fun d => next n b Q age w (w.k+d)) (reset Q (w.k+d) (count n age w (w.k+d))) ?_
  intro o t s hs
  have deep : depth b age w (w.k+d) = 1 := by rw [depth, if_neg (by omega)]
  simp only [next, if_neg (by omega : ¬ 10 < s), deep, shift, if_true]
  exact tag (w.k+d) (by omega) (by omega) o t s hs

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Middle
