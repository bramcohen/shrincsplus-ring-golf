import Uniform2752InteriorBandMandatoryRef

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (ceildivI mandatory)

theorem ceil_toNat (a b d : ℕ) (hd : 0 < d) :
    (ceildivI ((a : ℤ) - b) d).toNat = (a-b+(d-1))/d := by
  by_cases low : a ≤ b
  · have upper := ceil_le (a := a) (b := b) le_rfl le_rfl hd
    rw [Nat.sub_eq_zero_of_le low,zero_add,Nat.div_eq_of_lt (by omega : d-1 < d)] at upper ⊢
    omega
  have eq : (a : ℤ) - b + d - 1 = ((a-b+(d-1) : ℕ) : ℤ) := by omega
  rw [ceildivI,eq,← Int.natCast_ediv,Int.toNat_natCast]

private theorem scan_iff (xs : List ℤ) (n : ℕ) :
    (xs.tail.foldl max (xs.headD 0)).toNat ≤ n ↔ ∀ x ∈ xs, x.toNat ≤ n := by
  have aux (l : List ℤ) (a : ℤ) :
      (l.foldl max a).toNat ≤ n ↔ a.toNat ≤ n ∧ ∀ x ∈ l, x.toNat ≤ n := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih =>
      simp only [List.foldl_cons,ih,List.forall_mem_cons]
      rw [← and_assoc]
      exact and_congr (by omega) Iff.rfl
  cases xs with
  | nil => simp
  | cons a l => simpa using aux l a

theorem mandatory_exact (caps img : List ℕ) (C A : ℕ → ℕ) (e : ℕ)
    (known : ∀ k < 5, caps.getD k 0 = C (k+2))
    (measured : ∀ k < 5, img.getD k 0 = A (k+2)) :
    (mandatory caps img e).toNat =
      (Icc 2 6).sup (fun h => (A h - C h + (2^h - 1))/2^h) - 4*e := by
  let f (k : ℕ) := ceildivI ((img.getD k 0 : ℤ) - caps.getD k 0) (2^(k+2))
  let xs := (List.range 5).map f
  let val (h : ℕ) := (A h - C h + (2^h - 1))/2^h
  have term (k : ℕ) (hk : k < 5) : (f k).toNat = val (k+2) := by
    unfold f val
    rw [known k hk,measured k hk,ceil_toNat _ _ _ (by positivity)]
  have eq : (xs.tail.foldl max (xs.headD 0)).toNat = (Icc 2 6).sup val := by
    apply le_antisymm
    · apply (scan_iff xs _).mpr
      intro x hx
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      rw [term k (List.mem_range.mp hk)]
      exact le_sup (f := val) (mem_Icc.mpr (by have := List.mem_range.mp hk; omega))
    apply Finset.sup_le
    intro h hh
    obtain ⟨lo,hi⟩ := mem_Icc.mp hh
    have bound := (scan_iff xs _).mp le_rfl (f (h-2))
      (List.mem_map.mpr ⟨h-2,List.mem_range.mpr (by omega),rfl⟩)
    rw [term _ (by omega),Nat.sub_add_cancel lo] at bound
    exact bound
  change (xs.tail.foldl max (xs.headD 0) - 4*(e:ℤ)).toNat = (Icc 2 6).sup val - 4*e
  omega

#print axioms mandatory_exact
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
