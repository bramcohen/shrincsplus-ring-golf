import Uniform2752InteriorBandAgeOrder

/-! Interpret the factorial denominator in the short menu as
the product over fibers of the labelled age function. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {n : ℕ}

theorem count_age (g : Fin n → Fin 3) (a : Fin 3) :
    (ageList g).count (3 + a.val) = Fintype.card {i // g i = a} := by
  have e : ageList g = (List.ofFn (id : Fin n → Fin n)).map (fun i => 3 + (g i).val) := by
    rw [List.map_ofFn]; rfl
  have nd := List.nodup_ofFn.mpr (Function.injective_id (α := Fin n))
  rw [e,List.count_eq_length_filter,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup (nd.filter _),Fintype.card_subtype]
  congr 1
  ext i
  simp [List.mem_ofFn,Fin.val_inj]

theorem fact_eq (k : ℕ) : fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fact,ih,Nat.factorial_succ]

theorem denom_age (g : Fin n → Fin 3) :
    ((List.range 6).map fun a => fact ((ageList g).count a)).prod =
      ∏ a, (Fintype.card {i // g i = a}).factorial := by
  have zero (a : ℕ) (ha : a < 3) : (ageList g).count a = 0 := by
    apply List.count_eq_zero.mpr
    simp only [ageList,List.mem_ofFn]
    rintro ⟨i,e⟩
    omega
  have eq : List.range 6 = [0,1,2,3,4,5] := by decide
  rw [eq,Fin.prod_univ_three,← count_age g 0,← count_age g 1,← count_age g 2]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    zero 0 (by decide),zero 1 (by decide),zero 2 (by decide),fact_eq,
    Nat.factorial_zero,one_mul,mul_one,mul_assoc]
  rfl

#print axioms denom_age
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
