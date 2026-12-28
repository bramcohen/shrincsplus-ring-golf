import Uniform2752JoinBounds

/-! The unsigned length check at batch_draw uses the completed A ends,
including on uneven subtrees. -/

namespace Uniform2752.JoinLengths
open Uniform2752.JoinBounds
set_option autoImplicit false

theorem total {step side d p ed ep : W} {nx ny a : Nat}
    (h : Input true step side d p ed ep nx ny a) :
    ((ep - p + ed - d) >>> (5 : Nat)).toNat = nx+ny := by
  obtain ⟨hd,hp⟩ := h.complete rfl
  have ds := h.dsize
  have ps := h.psize
  have e : others nx ny a + draws nx ny a = nx+ny := by
    unfold others draws
    split <;> omega
  have sub (x y : W) (le : y.toNat ≤ x.toNat) :
      (x-y).toNat = x.toNat - y.toNat := by
    rw [BitVec.toNat_sub]
    omega
  have pLen : (ep-p).toNat = 32 * others nx ny a := by
    rw [sub _ _ (by omega)]
    omega
  have sum : (ep-p+ed).toNat = 32 * others nx ny a + ed.toNat := by
    rw [BitVec.toNat_add,pLen,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,sub _ _ (by omega)]
  omega

#print axioms total
end Uniform2752.JoinLengths
