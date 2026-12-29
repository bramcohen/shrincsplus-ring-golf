import Uniform2752InteriorBandSmallSize
import Uniform2752InteriorBandEmission

/-! At most five counts are tried at each of the two large
weights. This gives a uniform sort-fuel bound independent of load. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

private theorem fold_size {X Y : Type} (m : X → ℕ) (g : X → Y → X) (l : List Y)
    (u : ℕ) (h : ∀ x y, m (g x y) ≤ m x + u) (a : X) :
    m (l.foldl g a) ≤ m a + l.length*u := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
    exact (ih _).trans (by have := h a y; omega)

theorem leaf_size (K : Consts) (q : ℕ) (T : Terms) (Ks : List ℕ) (left : ℕ) :
    (leaf K q T Ks left).length ≤ T.length + 2000 := by
  unfold leaf
  dsimp only
  refine le_trans (fold_size List.length _ _ 1 (fun _ _ => le_rfl) _) ?_
  rw [mul_one]
  have le := degree K q left (Ks.foldl max 0) (4-Ks.length)
  exact Nat.add_le_add_left (small_size _ (le.trans (Nat.sub_le _ _))) _

theorem split_size (K : Consts) (q : ℕ) (f : ℕ) (T : Terms) (Ks : List ℕ) (left r : ℕ)
    (lim : r ≤ 32 * 2^f) :
    (Uniform2752InteriorBandTariff.split K q (f+1) T Ks left r).length ≤
      T.length + 2000*5^f := by
  induction f generalizing T Ks left r with
  | zero =>
    rw [Uniform2752InteriorBandTariff.split,pow_zero,mul_one]
    split
    · simp [tset]
    rw [if_pos (by norm_num at lim;omega)]
    exact leaf_size _ _ _ _ _
  | succ f ih =>
    have price : 2000 ≤ 2000*5^(f+1) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [Uniform2752InteriorBandTariff.split]
    split
    · rw [tset,List.length_cons]
      omega
    split
    · exact (leaf_size _ _ _ _ _).trans (Nat.add_le_add_left price _)
    rw [pow_succ,← mul_assoc] at lim
    have half : r / 2 ≤ 32 * 2^f := by omega
    refine le_trans (fold_size (fun a : Terms × Bool => a.1.length) _ _
      (2000*5^f) ?_ _) ?_
    · intro a n
      split
      · exact Nat.le_add_right _ _
      exact ih _ _ _ _ half
    rw [List.length_range,pow_succ,← mul_assoc 2000,Nat.mul_comm (2000*5^f)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

#print axioms split_size
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
