import Uniform2752InteriorBandArcWalk
import Uniform2752InteriorBandProfileCol

/-! Decode the five fields used by the minimal-set recurrence.
A right endpoint comes from the final arc and the left endpoint
from the first. The empty suffix remembers the previous age. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
open Finset Direct
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Key where
  m : ℕ
  g : ℕ
  a : ℕ
  z : ℕ
  e : ℕ
  deriving DecidableEq

def profile (S : Finset Arc) : Key :=
  ⟨S.card,(missing S).card,tag far S,tag near S,(early S).val⟩

def baseKey (r k : ℕ) : Key := ⟨0,128-r,0,if r = 128 then k+1 else 0,2⟩

def push (r : ℕ) (x : Arc) (v : Key) : Key :=
  ⟨v.m+1,v.g+(lo x-r),if lo x = 0 then x.1.val+1 else 0,v.z,min v.e x.1.val⟩

def readKey (r k : ℕ) : List Arc → Key
  | [] => baseKey r k
  | x :: xs => push r x (readKey (hi x) x.1.val xs)

private theorem early_insert (x : Arc) (S : Finset Arc) :
    (early (insert x S)).val = min (early S).val x.1.val := by
  apply le_antisymm
  · have a := (early_iff (insert x S) _).mp le_rfl
    exact le_min (show early (insert x S) ≤ early S from
      (early_iff S _).mpr fun y hy => a y (mem_insert_of_mem hy)) (a x (mem_insert_self _ _))
  let j : Fin 3 := ⟨min (early S).val x.1.val,by omega⟩
  change j ≤ early (insert x S)
  apply (early_iff _ _).mpr
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact min_le_right _ _
  exact (min_le_left _ _).trans ((early_iff S _).mp le_rfl y hy)

theorem tag_insert (f : Arc → Prop) [DecidablePred f] (x : Arc) (S : Finset Arc)
    (fresh : x ∉ S) : tag f (insert x S) = (if f x then x.1.val+1 else 0) + tag f S := by
  simp only [tag,sum_filter]
  rw [sum_insert fresh]
  by_cases h : f x <;> simp [h]

theorem read_eq (xs : List Arc) (r k : ℕ) (valid : ∀ x ∈ xs, x ∈ arcs)
    (inc : xs.Pairwise fun x y => lo x < lo y ∧ hi x < hi y)
    (prev : ∀ x ∈ xs, r < hi x) :
    readKey r k xs =
      ⟨xs.length,gapWalk r xs,tag far xs.toFinset,
        (if r = 128 then k+1 else 0) + tag near xs.toFinset,(early xs.toFinset).val⟩ := by
  induction xs generalizing r k with
  | nil => simp [readKey,baseKey,gapWalk,tag,early]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp inc
    have fresh : x ∉ xs.toFinset := fun h => lt_irrefl _ (first x (List.mem_toFinset.mp h)).1
    have noLeft : tag far xs.toFinset = 0 := by
      apply (zero _ _).mpr
      rintro ⟨y,hy,fy⟩
      have h := List.mem_toFinset.mp hy
      have ly := (edge y (valid y (by simp [h]))).1.mp fy
      have := (first y h).1
      omega
    have hx := valid x (by simp)
    have lt := (prev x (by simp)).trans_le (limits x hx).2
    rw [readKey,ih _ _ (fun y hy => valid y (by simp [hy])) tail (fun y hy => (first y hy).2),
      List.toFinset_cons,tag_insert far x _ fresh,tag_insert near x _ fresh,early_insert]
    simp only [push,gapWalk,List.length_cons,if_neg lt.ne,noLeft,zero_add,
      (edge x hx).1,(edge x hx).2.1,add_comm]

#print axioms read_eq
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
