import Uniform2752InteriorBandLift
import Uniform2752InteriorBandFeeSum

/-! Scale a class-price product by the common denominator.
Every occurrence of a weight contributes its own numerator. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandTariff Grid Parts Finset
open Uniform2752InteriorBandPrice (prodAt)
set_option autoImplicit false

theorem code_width : ∀ i : Kind, code (width i) = i.val := by decide +kernel

theorem unit_step (p : Kind → ℚ) (i : Kind) (xs : List ℕ) :
    units p (vector (width i :: xs)) = p i * units p (vector xs) := by
  unfold units
  have e (k : Kind) : p k ^ vector (width i :: xs) k =
      (if i = k then p k else 1) * p k ^ vector xs k := by
    by_cases eq : i = k
    · subst k
      simp [vector,pow_succ,mul_comm]
    simp [vector,injective_width.eq_iff,eq]
  simp_rw [e]
  rw [prod_mul_distrib]
  simp

def price (D : ℕ) (v : List ℕ) (i : Kind) : ℚ := (v.getD i.val 0 : ℚ) / D

theorem scaled (D : ℕ) (v xs : List ℕ) (pos : 0 < D) (ok : regular xs) :
    (D : ℚ)^xs.length * units (price D v) (vector xs) = prodAt v (xs.map code) := by
  induction xs with
  | nil => simp [units,vector,prodAt]
  | cons b xs ih =>
    have h := ok b (by simp)
    have rest := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    generalize idx b = i at h
    subst b
    rw [List.length_cons,pow_succ,unit_step,List.map_cons,code_width,prod_at,List.map_cons,
      List.prod_cons,Nat.cast_mul,← prod_at,← rest,price]
    have nz : (D : ℚ) ≠ 0 := by positivity
    field_simp

#print axioms scaled
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
