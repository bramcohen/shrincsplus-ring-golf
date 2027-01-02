import Uniform2752NonceSlotCount

/-! NonceSlotMarginal2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000

namespace Marginal
variable {B S A Y : Type} {D : Finset Query}
variable [Fintype B] [Fintype S] [Fintype A] [Fintype Y]
    {ker : B → Tables D → S × A × Y → ℚ} (dk : DecodedKernel ker)

variable [Nonempty S] [Nonempty A] (flat : Flat ker)

def rank (b : B) (h : Tables D) (p : S × A) :
    {i // label (dk.dec b h i) = p} ≃ Fin (dk.N / (Fintype.card S * Fintype.card A)) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,fibre_card dk flat])

def slots (b : B) (h : Tables D) :
    Fin dk.N ≃ (S × A) × Fin (dk.N / (Fintype.card S * Fintype.card A)) where
  toFun i := (label (dk.dec b h i),rank dk flat b h _ ⟨i,rfl⟩)
  invFun w := ((rank dk flat b h w.1).symm w.2).val
  left_inv i := congrArg Subtype.val
    ((rank dk flat b h (label (dk.dec b h i))).symm_apply_apply ⟨i,rfl⟩)
  right_inv := by
    rintro ⟨p,r⟩
    obtain ⟨⟨i,hp⟩,rfl⟩ := (rank dk flat b h p).surjective r
    subst p
    simp only [Equiv.symm_apply_apply]

def splitSlots {T : Type} (base : T → B) :
    (T × Tables D × Fin dk.N) ≃
      (T × (S × A) × Fin (dk.N / (Fintype.card S * Fintype.card A))) × Tables D where
  toFun w := ((w.1,slots dk flat (base w.1) w.2.1 w.2.2),w.2.1)
  invFun w := (w.1.1,w.2,(slots dk flat (base w.1.1) w.2).symm w.1.2)
  left_inv := by rintro ⟨t,h,i⟩; simp only [Equiv.symm_apply_apply]
  right_inv := by rintro ⟨⟨t,p⟩,h⟩; simp only [Equiv.apply_symm_apply]

include flat in
theorem split_label {T : Type} (base : T → B) (t : T) (h : Tables D) (i : Fin dk.N) :
    (splitSlots dk flat base (t,h,i)).1.2.1 = label (dk.dec (base t) h i) := rfl

open _root_.Alias29.Digest (Answer)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab)

theorem posterior_flat {K X : Type} [Fintype K] [Fintype X] [Nonempty K] [Nonempty X]
    (U : B → Tables D → S → Bool)
    (dec : B → Tables D → S → BitVec 256 → Option Answer)
    (words : B → Tables D → Salt × Message → BitVec 256) :
    Flat (fun b h (x : S × A × K × X × Option FibTab) =>
      posteriorProductWt (U b h) (dec b h) (words b h) x) := by
  intro b h s a
  exact posteriorProductWt_seed_salt_mass (K := K) (X := X) (U b h) (dec b h) (words b h) s a

#print axioms rank
#print axioms slots
#print axioms splitSlots
#print axioms split_label
#print axioms posterior_flat
end Marginal
end
end Uniform2752.Reader.ConcreteKernel
