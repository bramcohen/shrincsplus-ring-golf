import Uniform2754SmallBlend
namespace Uniform2754.Small
open Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem iterMono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) {f g : ℕ → ℚ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) (n : ℕ) :
    ∀ i, many a n f i ≤ many b n g i := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro i
    rw [many_succ,many_succ,addOwner,addOwner]
    exact add_le_add (ih _) (mul_le_mul hab (ih _) (nonneg_many ha hf n _) (ha.trans hab))

theorem enlarge {a : ℚ} (ha : 0 ≤ a) {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i)
    {n m : ℕ} (le : n ≤ m) : ∀ i, many a n f i ≤ many a m f i := by
  induction m,le using Nat.le_induction with
  | base => intro; exact le_rfl
  | succ m _ ih =>
    intro i
    rw [many_succ]
    exact (ih i).trans (le_add_of_nonneg_right (mul_nonneg ha (nonneg_many ha hf m _)))

theorem many_move (a b : ℚ) (n m : ℕ) (f : ℕ → ℚ) :
    many a n (many b m f) = many b m (many a n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [many_succ,ih,many_succ a,move]

theorem many_join (a : ℚ) (n m : ℕ) (f : ℕ → ℚ) :
    many a n (many a m f) = many a (n+m) f := by
  simp only [many,Function.iterate_add_apply]

def triple (n w h : ℕ) (r s t : ℚ) (f : ℕ → ℚ) :=
  many r n (many s w (many t h f)) 0

theorem triple_eq (n w h : ℕ) (r s t : ℚ) (f : ℕ → ℚ) :
    triple n w h r s t f =
    ∑ a ∈ range (n+1), (n.choose a:ℚ) *
    ∑ q ∈ range (w+1), (w.choose q:ℚ) *
    ∑ l ∈ range (h+1), (h.choose l:ℚ) * (r^a * s^q * t^l * f (a+q+l)) := by
  simp only [triple, expand, zero_add, coeff, mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro l _
  ring

/-- Overflow uses a padded pool and a single upper price for both age classes.
Choose f m = 0 below the cutoff. No monotonicity in m is assumed. -/
theorem overflow {n w h N : ℕ} {r s t peak : ℚ} {f : ℕ → ℚ}
    (fit : n+w+h ≤ N) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (sw : s ≤ peak) (sh : t ≤ peak) (hf : ∀ i, 0 ≤ f i) :
    triple n w h r s t f ≤ selected r peak N (h+w) f := by
  rw [selected_eq,many_move peak, Nat.add_comm h,← many_join peak]
  have inn := iterMono ht sh hf (fun i => le_rfl) h
  have mid := iterMono hs sw (nonneg_many ht hf h) inn w
  apply (iterMono hr le_rfl (nonneg_many hs (nonneg_many ht hf h) w) mid n 0).trans
  exact enlarge hr (nonneg_many (hs.trans sw) (nonneg_many (ht.trans sh) hf h) w)
    (by omega) 0

#print axioms overflow
#print axioms triple_eq
end
end Uniform2754.Small
