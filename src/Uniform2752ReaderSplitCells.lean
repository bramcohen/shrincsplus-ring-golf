import Uniform2752ReaderSelection

/-! ReaderResidualRows.lean uses a fixed residual type even when
the seed addresses vary with the key. Number only the complement. -/
namespace Uniform2752.Reader.Cells
open ShrincsGolf
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh (Rows)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

abbrev High := Fin (2^164)
abbrev ReplyWord := BitVec 256

def divide : ReplyWord ≃ High × Salt where
  toFun x := (⟨x.toNat / 2^92, by have := x.isLt; omega⟩, x.toNat)
  invFun p := BitVec.ofNat 256 (p.1.val * 2^92 + p.2.val)
  left_inv x := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 256 (x.toNat / 2^92 * 2^92 + (x.toNat : Salt).val)).toNat = x.toNat
    rw [BitVec.toNat_ofNat, ZMod.val_natCast]
    have := x.isLt
    omega
  right_inv p := by
    have := p.1.isLt
    have hs := ZMod.val_lt p.2
    apply Prod.ext
    · apply Fin.ext
      change (BitVec.ofNat 256 (p.1.val * 2^92 + p.2.val)).toNat / 2^92 = p.1.val
      rw [BitVec.toNat_ofNat]
      omega
    · apply ZMod.val_injective
      change ((BitVec.ofNat 256 (p.1.val * 2^92 + p.2.val)).toNat : Salt).val = p.2.val
      rw [BitVec.toNat_ofNat, ZMod.val_natCast]
      omega

def seedWords : (Message → ReplyWord) ≃ (Message → High) × Starts where
  toFun f := (fun m => (divide (f m)).1, fun m => (divide (f m)).2)
  invFun g m := divide.symm (g.1 m,g.2 m)
  left_inv f := funext fun m => divide.symm_apply_apply (f m)
  right_inv g := Prod.ext
    (funext fun m => congrArg Prod.fst (divide.apply_symm_apply (g.1 m,g.2 m)))
    (funext fun m => congrArg Prod.snd (divide.apply_symm_apply (g.1 m,g.2 m)))

abbrev Index := Message ⊕ (Message × Salt)

def rows : (Message × Salt → ReplyWord) ≃ Rows :=
  (Equiv.arrowCongr (Equiv.refl _) BitVec.equivFin.toEquiv).trans (Equiv.curry _ _ _)

variable {X : Type} [Fintype X] (addr : Index ↪ X)

abbrev Rem (X : Type) [Fintype X] := Fin (Fintype.card X - Fintype.card Index) → ReplyWord

def outside : {x : X // x ∉ Set.range addr} ≃ Fin (Fintype.card X - Fintype.card Index) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_congr (Equiv.ofInjective addr addr.injective).symm])

def separate : (X → ReplyWord) ≃ Rem X × (Index → ReplyWord) :=
  (Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range addr) (fun _ => ReplyWord)).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr ((outside addr).arrowCongr (Equiv.refl _))
      ((Equiv.ofInjective addr addr.injective).symm.arrowCongr (Equiv.refl _))))

abbrev Rest (X : Type) [Fintype X] := Rem X × (Message → High)

def splitTable : (X → ReplyWord) ≃ Rest X × Starts × Rows :=
  (separate addr).trans ((Equiv.prodCongr (Equiv.refl _)
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr seedWords rows))).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))

theorem start_at (f : X → ReplyWord) (m : Message) :
    (splitTable addr f).2.1 m = (f (addr (.inl m))).toNat := rfl

theorem row_at (f : X → ReplyWord) (m : Message) (s : Salt) :
    (splitTable addr f).2.2 m s = (f (addr (.inr (m,s)))).toFin := rfl

end
end Uniform2752.Reader.Cells
