import Alias29Decode
import Mathlib.Tactic
namespace Alias29.U2754.DigestP
open Alphabet
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
abbrev base : ℕ := 39*135*255^3
abbrev p : ℕ := 255^6
structure Point where
  h : Nat
  hpos : 0 < h
  T : Nat
  fit : (29*h)*T ≤ 12896*33546
abbrev Point.K (P : Point) : ℕ := 29*P.h
abbrev Point.limit (P : Point) : ℕ := P.K * P.T
theorem limit_le (P : Point) : P.limit ≤ 12896*33546 := P.fit
abbrev Raw := Fin (2^81)
abbrev Answer := Fin (2^256)
abbrev Limbs := Raw × Fin (2^50) × Fin (2^62) × Fin (2^63)
abbrev Parts := Fin (2^64) × Fin (2^14) × Fin (2^50) × Fin 4 × Fin (2^62) × Fin 2 × Fin (2^63)
def chunks : Answer ≃ Parts :=
  (takeLow (2^64) (2^192)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow (2^14) (2^178)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow (2^50) (2^128)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow 4 (2^126)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow (2^62) (2^64)).trans (Equiv.prodCongr (Equiv.refl _) (takeLow 2 (2^63)))))))))))
def rawBits : Raw ≃ Fin (2^64) × Fin (2^14) × Fin 4 × Fin 2 :=
  (takeLow (2^64) (2^17)).trans (Equiv.prodCongr (Equiv.refl _)
  ((takeLow (2^14) 8).trans (Equiv.prodCongr (Equiv.refl _) (takeLow 4 2))))
def reorder : Parts ≃ Limbs where
  toFun | (a,b,x,c,y,d,z) => (rawBits.symm (a,b,c,d),x,y,z)
  invFun | (l,x,y,z) => let (a,b,c,d) := rawBits l; (a,b,x,c,y,d,z)
  left_inv := by rintro ⟨a,b,x,c,y,d,z⟩; simp
  right_inv := by rintro ⟨l,x,y,z⟩; simp

def limbs := chunks.trans reorder
def good (P : Point) (s : Limbs) : Prop :=
  s.2.1.val/base < 12896 ∧ s.2.2.1.val/p < 16773 ∧ s.2.2.2.val/p < 33546 ∧
    s.2.1.val/base * 33546 + s.2.2.2.val/p < P.limit
abbrev Accepted (P : Point) := {x : Answer // good P (limbs x)}
abbrev Payload (P : Point) := Raw × Fin base × Fin P.limit × Fin 16773 × Fin p × Fin p

def forward (P : Point) (s : {s : Limbs // good P s}) : Payload P :=
  (s.val.1, ⟨s.val.2.1.val%base,Nat.mod_lt _ (by decide)⟩,
    ⟨_,s.property.2.2.2⟩,⟨_,s.property.2.1⟩,
    ⟨s.val.2.2.1.val%p,Nat.mod_lt _ (by decide)⟩,
    ⟨s.val.2.2.2.val%p,Nat.mod_lt _ (by decide)⟩)

def backward (P : Point) : Payload P → {s : Limbs // good P s}
  | (l,a,h,j,b,d) =>
    let x := h.val/33546*base+a.val
    let y := j.val*p+b.val
    let z := h.val%33546*p+d.val
    ⟨(l,⟨x,by have := limit_le P; unfold x; unfold base at *; omega⟩,
      ⟨y,by unfold y; unfold p at *; omega⟩,⟨z,by unfold z; unfold p at *; omega⟩), by
      have := limit_le P
      simp only [good,x,y,z]
      unfold base p at *
      omega⟩

def parsed (P : Point) : {s : Limbs // good P s} ≃ Payload P where
  toFun := forward P
  invFun := backward P
  left_inv := by
    rintro ⟨⟨l,x,y,z⟩,h⟩
    simp only [good] at h
    apply Subtype.ext
    simp only [forward,backward,Prod.mk.injEq,Fin.ext_iff,true_and]
    have := limit_le P
    unfold base p at *
    omega
  right_inv := by
    rintro ⟨l,a,h,j,b,d⟩
    simp only [forward,backward,Prod.mk.injEq,Fin.ext_iff,true_and]
    have := limit_le P
    unfold base p at *
    omega

def accepted (P : Point) : Accepted P ≃ Payload P :=
  (limbs.subtypeEquiv (p:=fun x => good P (limbs x)) (q:=good P) (fun _ => Iff.rfl)).trans (parsed P)
#print axioms accepted
end Alias29.U2754.DigestP
