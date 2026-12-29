import Uniform2752InteriorBandProdFactor
import Uniform2752InteriorBandItems

/-! Each extending term contributes an item for the full
prescription with the exact binomial multiplier. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff Grid Parts
set_option autoImplicit false

theorem lift_vector {J : List ℕ} (valid : regular J) (b : ℕ) :
    lift (vector J) b = J.count b := by
  by_cases h : b ∈ J
  · simp [lift,vector,valid b h]
  exact Nat.eq_zero_of_le_zero ((lift_le (le_refl (vector J)) b).trans
    (List.count_eq_zero_of_not_mem h).le) |>.trans (List.count_eq_zero_of_not_mem h).symm

theorem same_key {a b : List ℕ} (h : a.Perm b) : keyOf a = keyOf b := by
  have eq (xs : List ℕ) (s : ℕ) :
      xs.foldl (fun t i => t+5^i) s = s + (xs.map fun i => 5^i).sum := by
    induction xs generalizing s with
    | nil => simp
    | cons i xs ih => rw [List.foldl_cons,List.map_cons,List.sum_cons,ih,add_assoc]
  rw [keyOf,keyOf,eq,eq,(h.map (fun i => 5^i)).sum_eq]

theorem prescribed {xs J : List ℕ} (ord : xs.Pairwise (· ≤ ·)) (ok : regular xs)
    (vj : regular J) (ne : J ≠ []) (le : vector J ≤ vector xs) :
    ∃ L, L.Perm J ∧ (∀ b, L.count b ≤ xs.count b) ∧
      (L,ways (peak (vector xs)) (vector xs) (vector J)) ∈ (parts xs).drop 1 := by
  let j := lift (vector J)
  have sub : ∀ b, j b ≤ xs.count b := lift_le le
  have eq : (portion (runs xs) j).Perm J := List.perm_iff_count.mpr
    fun b => (Parts.counts xs ord j sub b).trans (lift_vector vj b)
  have nz : ∃ b, 0 < j b := by
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil J ne
    exact ⟨b,by unfold j; rw [lift_vector vj]; exact List.count_pos_iff.mpr hb⟩
  refine ⟨_,eq,fun b => (Parts.counts xs ord j sub b).le.trans (sub b),?_⟩
  rw [← extension_product xs ord ok]
  exact nonempty_item xs ord j sub nz

#print axioms prescribed
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
