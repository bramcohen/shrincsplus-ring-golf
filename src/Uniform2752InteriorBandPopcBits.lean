import Uniform2752InteriorBandSieveShortRef
import Mathlib

/-! Count bits of the reference mask using the same finite
range as the recursive population count. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Uniform2752InteriorBandSieveShortRef
set_option autoImplicit false

theorem popc_eq (n z : ℕ) :
    popc n z = ((range n).filter fun i => z.testBit i = true).card := by
  suffices popc n z = ∑ i ∈ range n, (if z.testBit i then 1 else 0) by
    rw [this,sum_boole,Nat.cast_id]
  induction n generalizing z with
  | zero => simp [popc]
  | succ n ih =>
    rw [popc,ih,sum_range_succ',add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [show (z/2).testBit i = z.testBit (i+1) from Nat.testBit_div_two_pow (n := 1) z i]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [pow_zero,Nat.div_one,decide_eq_true_eq]
    split <;> omega

def imageMask (h : ℕ) (ivs : List (ℕ × ℕ)) (start : ℕ) :=
  ivs.foldl (fun z iv => z ||| block iv.1 iv.2 h) start

theorem mask_member (h : ℕ) (ivs : List (ℕ × ℕ)) (start i : ℕ)
    (hit : (imageMask h ivs start).testBit i = true) :
    start.testBit i = true ∨ ∃ iv ∈ ivs, (block iv.1 iv.2 h).testBit i = true := by
  induction ivs generalizing start with
  | nil => exact Or.inl hit
  | cons a l ih =>
    rcases ih (start ||| block a.1 a.2 h) hit with e|⟨iv,mem,bit⟩
    · rw [Nat.testBit_or,Bool.or_eq_true] at e
      exact e.imp_right fun b => ⟨a,by simp,b⟩
    exact Or.inr ⟨iv,List.mem_cons_of_mem _ mem,bit⟩

#print axioms popc_eq
#print axioms mask_member
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
