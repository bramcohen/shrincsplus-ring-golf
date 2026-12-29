import Uniform2752InteriorBandDates
import Uniform2752InteriorBandSieveShortRef

/-! The 28 starting dates in the band budget are exactly the
dates scanned by the reference cap at these loads. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (capsOf)
set_option autoImplicit false

private theorem member_max (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl max a ∧ ∀ j ∈ l, j ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    obtain ⟨h,r⟩ := ih (max a j)
    rw [List.foldl_cons]
    exact ⟨(le_max_left _ _).trans h,fun i hi =>
      (List.mem_cons.mp hi).elim (fun e => e.symm ▸ (le_max_right _ _).trans h) (r i)⟩

theorem cap_le {q : ℕ} (hq : q ≤ 28) (K : ℕ → ℕ) {k : ℕ} (hk : k < 5) :
    cap K q (k+2) ≤ (capsOf q K).getD k 0 := by
  rw [capsOf,if_pos hq,List.getD,List.getElem?_eq_getElem (by simpa using hk),
    Option.getD_some,List.getElem_map,List.getElem_range,cap]
  refine Nat.add_le_add_right (Finset.sup_le fun j hj => ?_) _
  apply (member_max _ _).2
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr (mem_range.mp hj),rfl⟩

#print axioms cap_le
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
