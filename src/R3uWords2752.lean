import R3uFacts2752

/-! See R3uReturn2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def threeWords (w : Nat → BitVec 64) (a : Nat) :=
  (w (3*a)).toNat + 2^64 * (w (3*a+1)).toNat + 2^128 * (w (3*a+2)).toNat

theorem limb_div (x : BitVec 64) (y : Nat) :
    (x.toNat + 2^64*y)/2^64 = y := by
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt x.isLt,Nat.zero_add]

theorem limb_mod (x : BitVec 64) (y : Nat) :
    (x.toNat + 2^64*y)%2^64 = x.toNat := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.isLt]

theorem words_inverse (w : Nat → BitVec 64) (b : Nat) :
    w b = BitVec.ofNat 64 (threeWords w (b / 3) / 2^(64*(b%3))) := by
  generalize h : b / 3 = a
  have z : threeWords w a = (w (3*a)).toNat +
       2^64*((w (3*a+1)).toNat + 2^64*(w (3*a+2)).toNat) := by
    rw [Nat.mul_add (2^64),← Nat.add_assoc,← Nat.mul_assoc (2^64)]
    rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,z]
  have r : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have pos := (Nat.div_add_mod b 3).symm
  rw [h] at pos
  rcases r with e|e|e <;> rw [e] at pos
  · rw [e,show b = 3*a from pos,Nat.mul_zero,Nat.pow_zero,Nat.div_one,limb_mod]
  · rw [e,pos,Nat.mul_one,limb_div,limb_mod]
  · rw [e,pos,show (2:Nat)^(64*2) = 2^64*2^64 by rfl,
       ← Nat.div_div_eq_div_mul,limb_div,limb_div,Nat.mod_eq_of_lt (w _).isLt]

theorem words_tagged {d : Nat} (t : Tri d) (j : Fin (leaves d)) (a : Fin 3) :
    threeWords (taggedWord t j.val) a.val = (t j a).val := by
  have ha : a.val < 3 := a.isLt
  have eq (b : Nat) (hb : b < 3) : (3*a.val+b)/3%3 = a.val := by omega
  have mod (b : Nat) (hb : b < 3) : (3*a.val+b)%3 = b := by omega
  have e (b : Nat) (hb : b < 3) :
      taggedWord t j.val (3*a.val+b) = BitVec.ofNat 64 ((t j a).val / 2^(64*b)) := by
    unfold taggedWord
    rw [dif_pos j.isLt,mod b hb]
    have ind : (⟨(3*a.val+b)/3%3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = a := Fin.ext (eq b hb)
    rw [ind]
  unfold threeWords
  have z := e 0 (by decide)
  rw [Nat.add_zero] at z
  rw [z,e 1 (by decide),e 2 (by decide)]
  simp only [BitVec.toNat_ofNat]
  have bound := (t j a).isLt
  omega

theorem word_of_triple {d : ℕ} (t : Tri d) (j : Fin (leaves d)) (w : ℕ → BitVec 64)
    (eq : ∀ a : Fin 3, threeWords w a.val = (t j a).val)
    (b : ℕ) (hb : b < 9) : w b = taggedWord t j.val b := by
  let a : Fin 3 := ⟨b/3,by omega⟩
  have tag : threeWords w (b/3) = threeWords (taggedWord t j.val) (b/3) :=
    (eq a).trans (words_tagged t j a).symm
  rw [words_inverse w b,tag]
  exact (words_inverse (taggedWord t j.val) b).symm

#print axioms limb_div
#print axioms limb_mod
#print axioms words_inverse
#print axioms words_tagged
#print axioms word_of_triple
end Uniform2752.Reuse.Mask.LogRows
end
