import Uniform2754IncompleteD1RankColumn
namespace Uniform2754.SideEval.Wide.RankColumn
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

open _root_.Alias29.Alphabet (word)
abbrev fieldAt (a i t : ℕ) := _root_.Alias29.Alphabet.digit (word a i) t

def less (n t a d : ℕ) :=
  ones 16 n - column n 1 (column n t a + (16-d) * ones 16 n)

theorem wordAt (n i : ℕ) (f : ℕ → ℕ) (hi : i < n) (small : ∀ j < n, f j < 2^16) :
    word (vec 16 n f) i = f i := by
  delta word
  rw [Nat.mul_comm 16 i]
  exact digitVec small hi

theorem lessEq (n t a d : ℕ) (ht : t < 4) (hd : d < 16) :
    less n t a d = vec 16 n (fun i => if fieldAt a i t < d then 1 else 0) := by
  let f := fun i => fieldAt a i t + (16-d)
  have small (i : ℕ) : fieldAt a i t < 16 := Nat.mod_lt _ (by decide)
  have cap (i : ℕ) (_ : i < n) : f i < 2^16 := by
    have := small i
    unfold f
    omega
  have e : column n t a + (16-d)*ones 16 n = vec 16 n f := by
    rw [columnEq _ _ _ ht,onesEq _ _ (by decide),times,plus]
    simp only [mul_one,f,fieldAt]
  have hi : column n 1 (vec 16 n f) =
      vec 16 n (fun i => if fieldAt a i t < d then 0 else 1) := by
    rw [columnEq _ _ _ (by decide)]
    apply same
    intro i hit
    rw [wordAt n i f hit cap]
    delta _root_.Alias29.Alphabet.digit
    rw [pow_one]
    have := small i
    unfold f
    split <;> omega
  rw [less,e,hi,onesEq _ _ (by decide)]
  rw [minus (by intro i _; split <;> decide)]
  apply same
  intro i _
  split <;> rfl

#print axioms lessEq
end Uniform2754.SideEval.Wide.RankColumn
