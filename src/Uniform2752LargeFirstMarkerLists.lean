import Uniform2752LargeFirstMarkerDomain
import Uniform2752InteriorBandOrdered

/-! Expand the continuation with the same ordered interior lists
used for the first-root calculation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Contacts.Sieve.Large Contacts.Sieve.Small
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9500

def listFee (G : Finset ℤ) (c : ℕ) {n : ℕ} (a : Fin n → Marker) : ℚ :=
  ∏ i, (Contacts.Sieve.Small.weight G (a i)) / ((c - 8*i.val : ℕ) : ℚ)

theorem list_cons (G : Finset ℤ) (c : ℕ) {n : ℕ} (x : Marker) (a : Fin n → Marker) :
    listFee G c (Fin.cons x a : Fin (n+1) → Marker) =
      ((part G x).card : ℚ) / c * listFee G (c-8) a := by
  unfold listFee
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,mul_zero,Nat.sub_zero,Fin.val_succ,
    Nat.sub_sub,Contacts.Sieve.Small.weight]
  apply congrArg
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.mul_succ,Nat.add_comm (8 * i.val)]

theorem choices_ordered (G : Finset ℤ) (n c : ℕ) (S : Finset Marker)
    (pay : List Marker → ℚ) :
    choices (fun x => (part G x).card) n c S pay =
      ∑ a ∈ ordered n S, listFee G c a * pay (List.ofFn a) := by
  induction n generalizing c S pay with
  | zero => simp [choices,Contacts.Sieve.Small.ordered,listFee]
  | succ n ih =>
    rw [choices,Contacts.Sieve.Small.ordered,sum_biUnion]
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_image]
      · have eq : @Finset.erase Marker (Classical.typeDecidableEq Marker) S x =
            S.erase x := by congr; exact Subsingleton.elim _ _
        rw [eq,ih,mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [list_cons,mul_assoc,List.ofFn_succ]
        simp
      intro a _ b _ e
      funext i
      simpa using congrFun e i.succ
    intro x _ y _ ne
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,e⟩ := mem_image.mp hb
    exact ne (by simpa using congrFun e.symm 0)

theorem choices_interior (G : Finset ℤ) (n c : ℕ) (pay : List Marker → ℚ) :
    choices (fun x => (part G x).card) n c univ pay =
      ∑ a ∈ Contacts.Sieve.Small.supported n univ, listFee G c a * pay (List.ofFn a) := by
  rw [choices_ordered]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro a ha absent
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => absent (mem_filter.mpr ⟨ha,h⟩))
  refine mul_eq_zero_of_left (prod_eq_zero (mem_univ i) ?_) _
  simp [Contacts.Sieve.Small.weight,part,hi]

#print axioms choices_interior
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
