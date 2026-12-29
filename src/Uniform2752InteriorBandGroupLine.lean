import Uniform2752InteriorBandItemsSize
import Uniform2752InteriorBandOrderSort
import Uniform2752InteriorBandBuckets
import Uniform2752InteriorBandKeyDegree

/-! The full bucket of a nonempty prescription is passed to its
degree's row selector, even in the presence of key collisions. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff
set_option autoImplicit false

theorem perm (K : Consts) (q c : ℕ) : (sorted K q c).Perm (items K q c) :=
  Loop.sort_perm _ _ _

theorem in_lines (K : Consts) (q c : ℕ) (short : Short K q c)
    (len : (polynomial K q c).length =
      (Uniform2752InteriorBandTariff.split K q 3 [] [] c 128).length)
    (j : List ℕ) (pos : 0 < j.length) (cap : j.length ≤ 4)
    (live : Loop.bucket (keyOf j) (sorted K q c) ≠ []) :
    line (Loop.bucket (keyOf j) (sorted K q c)) ∈ lines K q c (j.length-1) := by
  have ord : Loop.ordered Prod.fst (sorted K q c) :=
    Loop.sorted Prod.fst 20 _ (item_count K q c short len)
  have group := Loop.grouped _ _ ord live
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,group,rfl⟩,?_⟩
  apply beq_of_eq
  rw [Nat.sub_add_cancel pos]
  cases h : Loop.bucket (keyOf j) (sorted K q c) with
  | nil => exact (live h).elim
  | cons p ps =>
    have hp : p ∈ Loop.bucket (keyOf j) (sorted K q c) := by rw [h]; simp
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hp
    obtain ⟨key,degree⟩ := item_key K q c short ((perm K q c).mem_iff.mp mem)
    exact Loop.key_degree degree pos cap (key.symm.trans (eq_of_beq eq))

#print axioms in_lines
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
