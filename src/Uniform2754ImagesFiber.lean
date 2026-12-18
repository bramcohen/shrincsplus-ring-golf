import Uniform2754ImagesBias
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def decode : List ℕ → ℕ
  | [] => 0
  | x::xs => x + P_F * decode xs

theorem reconstruct (n x : ℕ) :
    decode (coefsOf n x) + P_F^n * (x / P_F^n) = x := by
  induction n generalizing x with
  | zero => simp [coefsOf,decode]
  | succ n ih =>
    rw [coefsOf,decode,pow_succ',←Nat.div_div_eq_div_mul, mul_assoc,add_assoc,←mul_add,ih]
    exact Nat.mod_add_div x P_F

def fiber (l g : ℕ) (a : List ℕ) :=
  univ.filter fun x : Fin (raw l g) => coefsOf (grpCoefs l g) x.val = a

theorem fiberCard (l g : ℕ) (a : List ℕ) :
    (fiber l g a).card ≤ raw l g / modulus l g + 1 := by
  let f := fun x : Fin (raw l g) => x.val / modulus l g
  have hi : Set.InjOn f ↑(fiber l g a) := by
    intro x hx y hy he
    have X := reconstruct (grpCoefs l g) x.val
    have Y := reconstruct (grpCoefs l g) y.val
    rw [(mem_filter.mp hx).2] at X
    rw [(mem_filter.mp hy).2] at Y
    unfold f modulus at he
    rw [he] at X
    exact Fin.ext (X.symm.trans Y)
  rw [←card_image_of_injOn hi]
  apply le_trans (b:=(range (raw l g / modulus l g + 1)).card) _ (card_range _).le
  apply card_le_card
  intro n hn
  obtain ⟨x,_,rfl⟩ := mem_image.mp hn
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le))

theorem fiberRate (l g : ℕ) (hg : g < nGrps l) (a : List ℕ) :
    (fiber l g a).card * modulus l g * 2^127 ≤ raw l g * (2^127+1) := by
  have h := Nat.mul_le_mul_right (modulus l g) (fiberCard l g a)
  rw [add_mul,one_mul] at h
  have t := Nat.div_mul_le_self (raw l g) (modulus l g)
  rw [mul_add,mul_one]
  have s := ratio l g hg
  apply (Nat.mul_le_mul_right (2^127) (h.trans (Nat.add_le_add_right t _))).trans
  rw [add_mul]
  exact Nat.add_le_add_left s _
#print axioms fiberRate
end Alias29.U2754.Images
