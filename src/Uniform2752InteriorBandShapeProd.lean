import Uniform2752InteriorBandResidual

/-! The scale in an item clears one factor of the common
denominator per prescribed marker. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandPrice (prodAt)
set_option autoImplicit false

def Divides (K : Consts) := ∀ i < 8, K.shape.getD i 1 ∣ K.common ∧
  K.shape.getD i 1 = K.shape.getD i 0

theorem clear_scale (K : Consts) (dvd : Divides K) (j : List ℕ)
    (valid : ∀ i ∈ j, i < 8) :
    scale K j * prodAt K.shape j = K.common ^ j.length := by
  suffices aux : ∀ a : ℕ, j.foldl (fun s i => s * (K.common / K.shape.getD i 1)) a *
      prodAt K.shape j = a * K.common ^ j.length by
    simpa [scale] using aux 1
  induction j with
  | nil => simp [prodAt]
  | cons i j ih =>
    intro a
    obtain ⟨dv,eq⟩ := dvd i (valid i (by simp))
    have e : prodAt K.shape (i::j) = K.shape.getD i 1 * prodAt K.shape j := by
      simp only [Fees.prod_at,List.map_cons,List.prod_cons,eq]
    rw [List.foldl_cons,e,mul_left_comm,ih (fun k hk => valid k (by simp [hk])),
      List.length_cons,pow_succ]
    have h := Nat.div_mul_cancel dv
    calc
      _ = a * K.common^j.length * (K.common / K.shape.getD i 1 * K.shape.getD i 1) := by ring
      _ = _ := by rw [h,mul_assoc]

#print axioms clear_scale
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
