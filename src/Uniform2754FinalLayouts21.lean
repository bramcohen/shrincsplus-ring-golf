import Uniform2754FinalPacketTransfer21
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000

theorem coefs_mod (n v : ℕ) : coefsOf n (v % P_F^n) = coefsOf n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [coefsOf,pow_succ',Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,ih]

abbrev FieldTable := (i : Packet) → Fin (modulus i.1.val i.2.2.val)
def layoutOf (a : FieldTable) (i : Packet) :=
  coefsOf (grpCoefs i.1.val i.2.2.val) (a i).val

theorem layout_inj : Function.Injective layoutOf := by
  have h (a : FieldTable) (i : Packet) : decode (layoutOf a i) = (a i).val := by
    have e := reconstruct (grpCoefs i.1.val i.2.2.val) (a i).val
    have sm := (a i).isLt
    unfold modulus at sm
    rw [Nat.div_eq_of_lt sm,mul_zero,add_zero] at e
    exact e
  intro a b e
  funext i
  exact Fin.ext ((h a i).symm.trans ((congrArg decode (congrFun e i)).trans (h b i)))

private theorem sameImage {A B C : Type} [Fintype A] [Fintype B] [DecidableEq C]
    (f : A → C) (g : B → C) (l : ∀ x, ∃ y, g y = f x) (r : ∀ y, ∃ x, f x = g y) :
    univ.image f = univ.image g := by
  ext a
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩; exact l x
  · rintro ⟨y,rfl⟩; exact r y

theorem layout_image : layouts = univ.image layoutOf := by
  apply sameImage unpackCoefficients layoutOf
  · intro r
    let x : FieldTable := fun i => ⟨(r i).val % modulus i.1.val i.2.2.val,
      Nat.mod_lt _ (pow_pos (by decide +kernel : 0 < P_F) _)⟩
    exact ⟨x,funext fun i => coefs_mod (grpCoefs i.1.val i.2.2.val) (r i).val⟩
  intro x
  let r : RawTable := fun i => ⟨(x i).val, (x i).isLt.trans_le
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2^127)).trans (ratio _ _ i.2.2.isLt))⟩
  exact ⟨r,rfl⟩

theorem layouts_card : layouts.card = fieldCount := by
  rw [layout_image,card_image_of_injective _ layout_inj,card_univ]
  simp only [FieldTable,Fintype.card_pi,Fintype.card_fin,fieldCount]
#print axioms layouts_card
end
end Alias29.U2754.Images
