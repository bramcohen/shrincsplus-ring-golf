import Uniform2754IncompleteD1RankColumn
import Uniform2754IncompleteD1RankPop
namespace Uniform2754.SideEval.Wide.RankColumn
open Finset
set_option Elab.async false
open _root_.Alias29.Alphabet (word)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
section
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
end

def select (n a z mask t : ℕ) :=
  if mask.testBit t then less n t a (_root_.Alias29.Alphabet.digit z t) else ones 16 n

def acceptsAt (z mask t y : ℕ) :=
  !mask.testBit t || _root_.Alias29.Alphabet.digit y t < _root_.Alias29.Alphabet.digit z t

def keep (n a z mask : ℕ) : List ℕ → ℕ
  | [] => ones 16 n
  | t::ts => select n a z mask t &&& keep n a z mask ts

theorem selectEq (n a z mask t : ℕ) (ht : t < 4) :
    select n a z mask t =
      vec 16 n (fun i => (acceptsAt z mask t (word a i)).toNat) := by
  rw [select]
  split
  · rename_i e
    rw [lessEq n t a (_root_.Alias29.Alphabet.digit z t) ht (Nat.mod_lt _ (by decide))]
    apply same
    intro i _
    simp only [acceptsAt,e,Bool.not_true,Bool.false_or,fieldAt]
    split
    · rename_i lt
      rw [decide_eq_true lt]
      rfl
    · rename_i ge
      rw [decide_eq_false ge]
      rfl
  · rename_i e
    rw [onesEq _ _ (by decide)]
    simp [acceptsAt,Bool.eq_false_iff.mpr e]

theorem keepEq (n a z mask : ℕ) (ts : List ℕ) (ht : ∀ t ∈ ts, t < 4) :
    keep n a z mask ts =
      vec 16 n (fun i => (ts.all fun t => acceptsAt z mask t (word a i)).toNat) := by
  have bit (x : Bool) : x.toNat < 2^16 := by cases x <;> decide
  induction ts with
  | nil => rw [keep,onesEq _ _ (by decide)]; rfl
  | cons t ts ih =>
    rw [keep,selectEq _ _ _ _ _ (ht _ (by simp)),ih (fun j hj => ht j (by simp [hj])),
      band (fun _ _ => bit _) (fun _ _ => bit _)]
    apply same
    intro i _
    rw [List.all_cons]
    cases acceptsAt z mask t (word a i) <;>
      cases ts.all (fun j => acceptsAt z mask j (word a i)) <;> rfl

#print axioms keepEq
end Uniform2754.SideEval.Wide.RankColumn
