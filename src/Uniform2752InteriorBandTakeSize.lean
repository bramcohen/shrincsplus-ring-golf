import Uniform2752InteriorBandRunEq

/-! Bound parts by all subsets of the expanded weight list. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
open Uniform2752InteriorBandTariff
set_option autoImplicit false

private theorem repeated {X Y Z : Type} (xs : List X) (ys : List Y)
    (f : X → Y → Z) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem take_size (rs : List (ℕ × ℕ)) :
    (takes (rs.map Prod.snd)).length ≤ 2^(expand rs).length := by
  induction rs with
  | nil => simp [takes,expand]
  | cons p rs ih =>
    change (takes ((p :: rs).map Prod.snd)).length ≤ 2^(List.replicate p.2 p.1 ++ expand rs).length
    rw [List.map_cons,takes,repeated _ _ List.cons,List.length_range,List.length_append,
      List.length_replicate,pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self (n := p.2)) ih

theorem parts_size (xs : List ℕ) : (parts xs).length ≤ 2^xs.length := by
  have h := take_size (runs xs)
  rw [expand_runs] at h
  unfold parts
  dsimp only
  rw [List.length_map]
  exact h

theorem valid_take {rs : List (ℕ × ℕ)} {hs : List ℕ} (h : hs ∈ takes (rs.map Prod.snd)) :
    ((rs.zip hs).flatMap fun p => List.replicate p.2 p.1.1).length ≤ (expand rs).length := by
  induction rs generalizing hs with
  | nil => simp [expand]
  | cons p rs ih =>
    rw [List.map_cons,takes,List.mem_flatMap] at h
    obtain ⟨i,hi,m⟩ := h
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp m
    rw [List.zip_cons_cons,List.flatMap_cons,List.length_append,List.length_replicate]
    change _ ≤ (List.replicate p.2 p.1 ++ expand rs).length
    rw [List.length_append,List.length_replicate]
    exact Nat.add_le_add (Nat.le_of_lt_succ (List.mem_range.mp hi)) (ih hy)

theorem part_length {xs : List ℕ} {p : List ℕ × ℕ} (h : p ∈ parts xs) :
    p.1.length ≤ xs.length := by
  obtain ⟨hs,hh,rfl⟩ := List.mem_map.mp h
  have le := valid_take (rs := runs xs) hh
  rw [expand_runs] at le
  exact le

#print axioms parts_size
#print axioms part_length
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
