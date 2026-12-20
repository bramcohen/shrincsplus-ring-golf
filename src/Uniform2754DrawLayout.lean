import Uniform2754DrawDigest
import Mathlib.Tactic.Ring
import Uniform2754DrawMap
import Alias29Masks
namespace Alias29.U2754.Digest
open Alphabet
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
abbrev X := Fin 512
abbrev Ranks := Fin (255^15)
abbrev Route := Fin 64 × Fin (2^46)
abbrev Aux := Route × Ranks × Fin 98791 × Fin 16773
abbrev Low := X × X × Fin 128 × Fin 16 × Route
abbrev Top := Fin 39 × Fin 135 × Fin 255 × Fin 255 × Fin 255
abbrev RankParts := Fin 255 × Fin 255 × Fin p × Fin p × Fin 255
abbrev Decomposed := Low × Top × (Fin 98791 × Fin 4379) × Fin 16773 × Fin p × Fin p
abbrev Joined := (Fin 128 × Fin 39) × (Fin 16 × Fin 135) × Fin 4379
abbrev Repacked := X × X × Joined × Route × RankParts × Fin 98791 × Fin 16773

def lo : Raw ≃ Low :=
  (takeLow 512 (2^72)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow 512 (2^63)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow 128 (2^56)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow 16 (2^52)).trans (Equiv.prodCongr (Equiv.refl _) (takeLow 64 (2^46)))))))))
def topPart : Fin base ≃ Top :=
  (takeLow 39 (135*255^3)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow 135 (255^3)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow 255 (255^2)).trans (Equiv.prodCongr (Equiv.refl _) (takeLow 255 255))))))
def ranks : Ranks ≃ RankParts :=
  (takeLow 255 (255^14)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow 255 (255^13)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow p (255^7)).trans (Equiv.prodCongr (Equiv.refl _) (takeLow p 255))))))
def fields : Payload ≃ Decomposed :=
  Equiv.prodCongr lo (Equiv.prodCongr topPart
    (Equiv.prodCongr (takeLow 98791 4379) (Equiv.refl _)))

def permute : Decomposed ≃ Repacked where
  toFun
    | ((x,y,a,b,r),(c,d,u,v,z),(h,i),j,s,t) => (x,y,((a,c),(b,d),i),r,(u,v,s,t,z),h,j)
  invFun
    | (x,y,((a,c),(b,d),i),r,(u,v,s,t,z),h,j) => ((x,y,a,b,r),(c,d,u,v,z),(h,i),j,s,t)
  left_inv _ := rfl
  right_inv _ := rfl

def joined : Joined ≃ Input :=
  Equiv.prodCongr (takeLow 128 39).symm
    (Equiv.prodCongr (takeLow 16 135).symm (Equiv.refl _))
def mapped : Repacked ≃ X × X × Output × Aux :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (joined.trans positionEquiv) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr ranks.symm (Equiv.refl _)))))

abbrev Place := S0 X
abbrev Choice (s : Place) := Label (s.2.1,s.2.2.2) × Aux
abbrev Physical := Σ s : Place, Choice s
def order : X × X × Output × Aux ≃ Physical where
  toFun | (x,y,⟨(a,b),z⟩,c) => ⟨(x,a,y,b),z,c⟩
  invFun | ⟨(x,a,y,b),z,c⟩ => (x,y,⟨(a,b),z⟩,c)
  left_inv _ := rfl
  right_inv _ := rfl
def layout : Accepted ≃ Physical :=
  accepted.trans (fields.trans (permute.trans (mapped.trans order)))

instance decideGood (s : Limbs) : Decidable (good s) := by unfold good; infer_instance
theorem cardinality : Fintype.card Accepted =
    2^81 * 39 * 135 * 255^15 * 16773 * 4379 * 98791 := by
  rw [Fintype.card_congr accepted]
  simp only [Payload,Raw,Fintype.card_prod,Fintype.card_fin]
  decide +kernel
theorem localSize (s : Place) : Fintype.card (Choice s) =
    rawMass s * (151 * 64 * 2^46 * 255^15 * 98791 * 16773) := by
  simp only [Choice,Label,Aux,Route,Ranks,rawMass,Fintype.card_prod,Fintype.card_fin]
  ring
#print axioms layout
#print axioms cardinality
#print axioms localSize
end Alias29.U2754.Digest
