import Uniform2752Fresh
import Alias29Scan
import Uniform2752Clash
namespace Uniform2752.Residues
open Uniform2752.Clash (Limb limb)
open Alias29.Shortage
noncomputable section
set_option autoImplicit false
abbrev Pad (l : ℕ) := Fin (2^64) × Fin (2^(128-l))

def split128 (l : ℕ) (hl : l ≤ 128) :
    Fin (2^128) ≃ Fin (2^(128-l)) × Fin (2^l) :=
  ((finProdFinEquiv.trans (finCongr (by rw [← pow_add,Nat.sub_add_cancel hl])))).symm

def bits (l : ℕ) (hl : l ≤ 128) : Ans ≃ Pad l × Limb l :=
  BitVec.equivFin.toEquiv.trans (((finProdFinEquiv.trans
    (finCongr (show 2^128 * 2^128 = (2^256:ℕ) by norm_num))).symm).trans
    (((split128 64 (by decide)).prodCongr (split128 l hl)).trans
      (Equiv.prodProdProdComm _ _ _ _)))

theorem bits_hi {l : ℕ} (hl : l ≤ 128) (v : Ans) :
    ((bits l hl v).2.1).val = v.toNat / 2^128 % 2^64 := rfl

theorem bits_lo {l : ℕ} (hl : l ≤ 128) (v : Ans) :
    ((bits l hl v).2.2).val = v.toNat % 2^l := by
  change (v.toNat % 2^128) % 2^l = _
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hl)

theorem bits_value {l : ℕ} (hl : l ≤ 128) (v : Ans) :
    (limb (2^64) l (bits l hl v).2).val =
      v.toNat % 2^l + 2^l * (v.toNat / 2^128 % 2^64 % 131) := by
  change ((bits l hl v).2.2).val + 2^l * (((bits l hl v).2.1).val % 131) = _
  rw [bits_hi,bits_lo]

theorem same120 (v : Ans) :
    (limb (2^64) 120 (bits 120 (by decide) v).2).val = (merkleNodeOf v).toNat := by
  rw [bits_value,toNat_merkle, Nat.mul_comm]
  rfl

def splitTape (P γ : Type) (l : ℕ) (hl : l ≤ 128) :
    P × (γ → Ans) ≃ (P × (γ → Pad l)) × (γ → Limb l) :=
  ((Equiv.refl P).prodCongr (((Equiv.refl γ).arrowCongr (bits l hl)).trans
    (Equiv.arrowProdEquivProdArrow γ (fun _ => Pad l) (fun _ => Limb l)))).trans
    (Equiv.prodAssoc _ _ _).symm

theorem readTape {P γ : Type} {l : ℕ} (hl : l ≤ 128) (p : P) (h : γ → Ans) (x : γ) :
    (splitTape P γ l hl (p,h)).2 x = (bits l hl (h x)).2 := rfl
#print axioms bits_value
#print axioms same120
#print axioms readTape
end
end Uniform2752.Residues
