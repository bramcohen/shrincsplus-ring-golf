import Uniform2754DrawPDigest
import Uniform2754DrawPMap
import Alias29Masks
namespace Alias29.U2754.DigestP
open Alphabet
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
abbrev X := Fin 512
abbrev Ranks := Fin (255^15)
abbrev Route := Fin 64 × Fin (2^46)
abbrev Aux (P : Point) := Route × Ranks × Fin P.T × Fin 16773
abbrev Low := X × X × Fin 128 × Fin 16 × Route
abbrev Top := Fin 39 × Fin 135 × Fin 255 × Fin 255 × Fin 255
abbrev RankParts := Fin 255 × Fin 255 × Fin p × Fin p × Fin 255
abbrev Decomposed (P : Point) := Low × Top × (Fin P.T × Fin P.K) × Fin 16773 × Fin p × Fin p
abbrev Joined (P : Point) := (Fin 128 × Fin 39) × (Fin 16 × Fin 135) × Fin P.K
abbrev Repacked (P : Point) := X × X × Joined P × Route × RankParts × Fin P.T × Fin 16773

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
def fields (P : Point) : Payload P ≃ Decomposed P :=
  Equiv.prodCongr lo (Equiv.prodCongr topPart
    (Equiv.prodCongr (takeLow P.T P.K) (Equiv.refl _)))

def permute (P : Point) : Decomposed P ≃ Repacked P where
  toFun
    | ((x,y,a,b,r),(c,d,u,v,z),(h,i),j,s,t) => (x,y,((a,c),(b,d),i),r,(u,v,s,t,z),h,j)
  invFun
    | (x,y,((a,c),(b,d),i),r,(u,v,s,t,z),h,j) => ((x,y,a,b,r),(c,d,u,v,z),(h,i),j,s,t)
  left_inv _ := rfl
  right_inv _ := rfl

def joined (P : Point) : Joined P ≃ MapP.Input P.h :=
  Equiv.prodCongr (takeLow 128 39).symm
    (Equiv.prodCongr (takeLow 16 135).symm (Equiv.refl _))
def mapped (P : Point) : Repacked P ≃ X × X × MapP.Output P.h × Aux P :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr ((joined P).trans (MapP.positionEquiv P.h)) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr ranks.symm (Equiv.refl _)))))

abbrev Place := S0 X
abbrev Choice (P : Point) (s : Place) := MapP.Label P.h (s.2.1,s.2.2.2) × Aux P
abbrev Physical (P : Point) := Σ s : Place, Choice P s
def order (P : Point) : X × X × MapP.Output P.h × Aux P ≃ Physical P where
  toFun | (x,y,⟨(a,b),z⟩,c) => ⟨(x,a,y,b),z,c⟩
  invFun | ⟨(x,a,y,b),z,c⟩ => (x,y,⟨(a,b),z⟩,c)
  left_inv _ := rfl
  right_inv _ := rfl
def layout (P : Point) : Accepted P ≃ Physical P :=
  (accepted P).trans ((fields P).trans ((permute P).trans ((mapped P).trans (order P))))

instance decideGood (P : Point) (s : Limbs) : Decidable (good P s) := by unfold good; infer_instance
theorem cardinality (P : Point) : Fintype.card (Accepted P) =
    2^81 * 39 * 135 * 255^15 * 16773 * P.K * P.T := by
  rw [Fintype.card_congr (accepted P)]
  simp only [Payload,Raw,base,p,Point.limit,Point.K,Fintype.card_prod,Fintype.card_fin]
  ring
theorem localSize (P : Point) (s : Place) : Fintype.card (Choice P s) =
    rawMass s * (P.h * 64 * 2^46 * 255^15 * P.T * 16773) := by
  simp only [Choice,MapP.Label,Aux,Route,Ranks,rawMass,Fintype.card_prod,Fintype.card_fin]
  ring
#print axioms layout
#print axioms cardinality
#print axioms localSize
end Alias29.U2754.DigestP
