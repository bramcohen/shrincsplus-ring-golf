import Uniform2752InteriorBandAgeOrder

/-! A sorted reference key retains the multiset of erased ages
and the weight of any ordering. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem insert_perm (a : ℕ) (l : List ℕ) : List.Perm (insertSorted a l) (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    rw [insertSorted]
    split
    · exact List.Perm.refl _
    exact (ih.cons b).trans (List.Perm.swap _ _ _)

theorem sorted_perm (l : List ℕ) : List.Perm (sortNat l) l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (insert_perm a (sortNat l)).trans (ih.cons a)

theorem mult_perm {l r : List ℕ} (h : List.Perm l r) : mult l = mult r := by
  have eq : (fun a => fact (l.count a)) = (fun a => fact (r.count a)) :=
    funext fun a => congrArg fact (h.count_eq a)
  rw [mult,mult,h.length_eq,eq,(h.map (fun a => 2 ^ (a + 1) - 1 : ℕ → ℕ)).prod_eq]

def ageWeight (l : List ℕ) : ℕ := (l.map fun a => 2 ^ (a+1) - 1).prod

theorem weight_of_perm {n : ℕ} {g : Fin n → Fin 3} {l : List ℕ}
    (h : List.Perm (ageList g) l) : ∏ i, units (g i) = (ageWeight l : ℚ) := by
  let f : ℕ → ℕ := fun a => 2 ^ (a+1) - 1
  have e : ageWeight l = ∏ i, f (3 + (g i).val) := by
    change (l.map f).prod = _
    rw [← (h.map f).prod_eq,ageList,List.map_ofFn]
    exact List.prod_ofFn
  rw [e,Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  have eq (j : Fin 3) : units j = (f (3 + j.val) : ℚ) := by
    fin_cases j <;> norm_num [units,f]
  exact eq _

#print axioms weight_of_perm
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
