import Uniform2754DrawLayout

/-! Section 3.2. One candidate message digest. Keep the public limb
split, route, ranks and rectangle. The combined carry now has K = 5713
values and the compared mark has T = 75723. The old 4379 × 98791 grid
has a different cutoff and a different division into those fields.
The candidate signer's agreement with this layout remains to be shown. -/
namespace Uniform2752.Digest
open Alias29 (S0 Position multiplicity index point index_point point_index rawMass)
open Alias29.Alphabet (takeLow)
open Alias29.U2754.Digest (X Route Ranks Raw Low Top RankParts limbs base p lo topPart ranks)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

abbrev Place := S0 X
abbrev limit := 5713 * 75723
abbrev Token := Fin 75723

theorem dimensions :
    5713 = 29 * 197 ∧ 75723 = 12896 * 33546 / 5713 ∧
    limit ≤ 12896 * 33546 ∧ 12896 * 33546 < 5713 * (75723 + 1) := by decide

/-- The combined quotient is checked before splitting off the mark. -/
def good (a : BitVec 256) : Prop :=
  let x := limbs a.toFin
  x.2.1.val / base < 12896 ∧ x.2.2.1.val / p < 16773 ∧ x.2.2.2.val / p < 33546 ∧
    x.2.1.val / base * 33546 + x.2.2.2.val / p < limit

instance (a : BitVec 256) : Decidable (good a) := by unfold good; infer_instance

abbrev Accepted := {a : BitVec 256 // good a}
abbrev Payload := Raw × Fin base × Fin limit × Fin 16773 × Fin p × Fin p

/-- The new cutoff is 290 smaller. Restrict the old parser before
splitting up its combined quotient. -/
private def parse : Accepted ≃ Payload :=
  let below (x : Alias29.U2754.Digest.Payload) := x.2.2.1.val < limit
  let e := Alias29.U2754.Digest.accepted
  let restrict : Accepted ≃ {a // below (e a)} := {
    toFun := fun ⟨a,h⟩ =>
      ⟨⟨a.toFin, h.1, h.2.1, h.2.2.1, h.2.2.2.trans_le (by decide)⟩, h.2.2.2⟩
    invFun := fun ⟨⟨a,h⟩,h'⟩ => ⟨BitVec.ofFin a, h.1, h.2.1, h.2.2.1, h'⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let trim : {x // below x} ≃ Payload := {
    toFun := fun ⟨(l,a,h,t),hh⟩ => (l,a,⟨h.val, hh⟩,t)
    invFun := fun (l,a,h,t) => ⟨(l,a,⟨h.val,h.isLt.trans_le (by decide)⟩,t),h.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  restrict.trans ((e.subtypeEquiv (q := below) (fun _ => Iff.rfl)).trans trim)

abbrev Cell := Σ v : Position, Fin (multiplicity v.1 v.2)

/-- Both weighted coordinates are obtained from the same rectangle
as before. The quotient by 29 remains separate. -/
private def rectangle : Fin 312698880 ≃ Cell where
  toFun r :=
    let v := point r
    let h := index_point r r.isLt
    ⟨(⟨v.1,h.1⟩, ⟨v.2.1,h.2.1⟩), ⟨v.2.2,h.2.2.1⟩⟩
  invFun c := ⟨index c.1.1 c.1.2 c.2,
    (point_index _ _ _ c.1.1.isLt c.1.2.isLt c.2.isLt).1⟩
  left_inv r := Fin.ext (index_point r r.isLt).2.2.2
  right_inv c := by
    have ext (a b : Cell)
        (h : (a.1.1.val,a.1.2.val,a.2.val) = (b.1.1.val,b.1.2.val,b.2.val)) :
        a = b := by
      rcases a with ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,⟨z,hz⟩⟩
      rcases b with ⟨⟨⟨x',hx'⟩,⟨y',hy'⟩⟩,⟨z',hz'⟩⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl
    exact ext _ _ (point_index _ _ _ c.1.1.isLt c.1.2.isLt c.2.isLt).2

abbrev Joined := (Fin 128 × Fin 39) × (Fin 16 × Fin 135) × Fin 5713

private def position : Joined ≃ Cell × Fin 197 :=
  let e : Joined ≃ Fin 4992 × Fin 2160 × Fin 29 × Fin 197 :=
    Equiv.prodCongr (takeLow 128 39).symm
      (Equiv.prodCongr (takeLow 16 135).symm (takeLow 29 197))
  let f : Fin 312698880 ≃ Fin 4992 × Fin 2160 × Fin 29 :=
    (takeLow 4992 (2160*29)).trans
      (Equiv.prodCongr (Equiv.refl _) (takeLow 2160 29))
  let g : Fin 4992 × Fin 2160 × Fin 29 × Fin 197 ≃
      (Fin 4992 × Fin 2160 × Fin 29) × Fin 197 :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm).trans
      (Equiv.prodAssoc _ _ _).symm
  e.trans (g.trans (Equiv.prodCongr (f.symm.trans rectangle) (Equiv.refl _)))

abbrev Choice (s : Place) := Fin 197 × Fin (rawMass s) × Route × Ranks × Fin 16773
abbrev Packet := Σ s : Place, Choice s
abbrev Parts := Low × Top × (Token × Fin 5713) × Fin 16773 × Fin p × Fin p
abbrev Fields := X × X × Joined × Route × RankParts × Fin 16773 × Token

private def arrange : Parts ≃ Fields where
  toFun
    | ((x,y,a,b,r),(c,d,u,v,z),(h,i),j,s,t) => (x,y,((a,c),(b,d),i),r,(u,v,s,t,z),j,h)
  invFun
    | (x,y,((a,c),(b,d),i),r,(u,v,s,t,z),j,h) => ((x,y,a,b,r),(c,d,u,v,z),(h,i),j,s,t)
  left_inv _ := rfl
  right_inv _ := rfl

private def packet : X × X × (Cell × Fin 197) × Route × Ranks × Fin 16773 × Token ≃
    Packet × Token where
  toFun
    | (x,y,(⟨(a,b),z⟩,q),r,t,j,h) => (⟨(x,a,y,b),q,z,r,t,j⟩,h)
  invFun
    | (⟨(x,a,y,b),q,z,r,t,j⟩,h) => (x,y,(⟨(a,b),z⟩,q),r,t,j,h)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Separating the compared mark leaves every other field available
to the function computing its expected value. -/
def layout : Accepted ≃ Packet × Token :=
  let parts : Payload ≃ Parts := Equiv.prodCongr lo (Equiv.prodCongr topPart
    (Equiv.prodCongr (takeLow 75723 5713) (Equiv.refl _)))
  let fields := Equiv.prodCongr (Equiv.refl X) (Equiv.prodCongr (Equiv.refl X)
    (Equiv.prodCongr position (Equiv.prodCongr (Equiv.refl Route)
      (Equiv.prodCongr ranks.symm (Equiv.refl (Fin 16773 × Token))))))
  parse.trans (parts.trans (arrange.trans (fields.trans packet)))

#print axioms dimensions
#print axioms layout
end Uniform2752.Digest
