import Uniform2752InteriorBandItems
import Uniform2752InteriorBandSplitSize
import Uniform2752InteriorBandTakeSize

/-! At most 50,000 polynomial terms with at most 16 items each.
Twenty levels of mergesort therefore suffice. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff
set_option autoImplicit false

def Short (K : Consts) (q c : ℕ) := ∀ t ∈ polynomial K q c, t.1.length ≤ 4

theorem item_count (K : Consts) (q c : ℕ) (short : Short K q c)
    (len : (polynomial K q c).length =
      (Uniform2752InteriorBandTariff.split K q 3 [] [] c 128).length) :
    (items K q c).length ≤ 2^20 := by
  have bound : (polynomial K q c).length ≤ 50000 := by
    rw [len]
    exact Loop.split_size K q 2 [] [] c 128 (by decide)
  refine le_trans (Loop.flat_length (polynomial K q c) (entries K) 16 ?_) (by omega)
  intro t ht
  rw [entries,List.length_map,List.length_drop]
  have lim := (Parts.parts_size t.1).trans (Nat.pow_le_pow_right
    (by decide : 0 < 2) (short t ht))
  omega

theorem item_key (K : Consts) (q c : ℕ) (short : Short K q c)
    {a : Item} (h : a ∈ items K q c) : a.1 = keyOf a.2.1 ∧ a.2.1.length ≤ 4 := by
  obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  refine ⟨rfl,?_⟩
  change (p.1.map code).length ≤ 4
  rw [List.length_map]
  exact (Parts.part_length (List.mem_of_mem_drop hp)).trans (short t ht)

#print axioms item_count
#print axioms item_key
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
