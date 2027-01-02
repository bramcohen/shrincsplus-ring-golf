import ReaderConcreteKernel2752
import ReaderPosteriorWeights2752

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

def label (x : S × A × Y) := (x.1,x.2.1)

def group {I : Type} (f : I → S × A × Y) (p : S × A) :
    {i // label (f i) = p} ≃ Σ y : Y, {i // f i = (p.1,p.2,y)} where
  toFun i := ⟨(f i.val).2.2,i.val,by
    have fst : (f i.val).1 = p.1 := congrArg (fun x : S × A => x.1) i.property
    have snd : (f i.val).2.1 = p.2 := congrArg (fun x : S × A => x.2) i.property
    exact Prod.ext fst (Prod.ext snd rfl)⟩
  invFun t := ⟨t.2.val,by rw [t.2.property]; rfl⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨y,i,eq⟩
    have last : (f i).2.2 = y := congrArg (fun x => x.2.2) eq
    subst y
    rfl

variable [Fintype B] [Fintype S] [Fintype A] [Fintype Y]
    {ker : B → Tables D → S × A × Y → ℚ} (dk : DecodedKernel ker)

def Flat (ker : B → Tables D → S × A × Y → ℚ) : Prop :=
  ∀ b h s a, (∑ y : Y, ker b h (s,a,y)) =
    ((Fintype.card S : ℚ) * (Fintype.card A : ℚ))⁻¹

theorem fibre_mass (flat : Flat ker) (b : B) (h : Tables D) (p : S × A) :
    (Fintype.card {i // label (dk.dec b h i) = p} : ℚ) =
      dk.N * ((Fintype.card S : ℚ) * (Fintype.card A : ℚ))⁻¹ := by
  rw [Fintype.card_congr (group (dk.dec b h) p),Fintype.card_sigma,Nat.cast_sum]
  calc
    _ = ∑ y : Y, (dk.N : ℚ) * ker b h (p.1,p.2,y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← dk.count b h (p.1,p.2,y)]
      exact congrArg (fun ft : Fintype {i : Fin dk.N // dk.dec b h i = (p.1,p.2,y)} =>
        (@Fintype.card _ ft : ℚ)) (Subsingleton.elim _ _)
    _ = _ := by rw [← Finset.mul_sum,flat b h p.1 p.2]

/-- Forget the salt coordinate to obtain the seed marginal used by shifted row counts. -/
theorem seed_fibre_mass [Nonempty S] [Nonempty A] (flat : Flat ker)
    (b : B) (h : Tables D) (s : S) :
    (Fintype.card {i : Fin dk.N // (dk.dec b h i).1 = s} : ℚ) =
      (dk.N : ℚ) / Fintype.card S := by
  let partition : {i : Fin dk.N // (dk.dec b h i).1 = s} ≃
      Σ a : A, {i : Fin dk.N // label (dk.dec b h i) = (s,a)} :=
    { toFun := fun i => ⟨(dk.dec b h i.val).2.1,i.val,Prod.ext i.property rfl⟩
      invFun := fun p => ⟨p.2.val,congrArg Prod.fst p.2.property⟩
      left_inv := fun i => Subtype.ext rfl
      right_inv := by
        rintro ⟨a,i,hi⟩
        have eq : (dk.dec b h i).2.1 = a := congrArg Prod.snd hi
        subst a
        rfl }
  rw [Fintype.card_congr partition,Fintype.card_sigma,Nat.cast_sum]
  simp_rw [fibre_mass dk flat]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hs : (Fintype.card S : ℚ) ≠ 0 := by positivity
  have ha : (Fintype.card A : ℚ) ≠ 0 := by positivity
  field_simp [hs,ha]

theorem fibre_card [Nonempty S] [Nonempty A] (flat : Flat ker)
    (b : B) (h : Tables D) (p : S × A) :
    Fintype.card {i // label (dk.dec b h i) = p} =
      dk.N / (Fintype.card S * Fintype.card A) := by
  let n := Fintype.card {i // label (dk.dec b h i) = p}
  let d := Fintype.card S * Fintype.card A
  have pos : 0 < d := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have mass : (n : ℚ) = (dk.N : ℚ) / d := by
    rw [div_eq_mul_inv,show (d : ℚ) = (Fintype.card S : ℚ) * Fintype.card A from Nat.cast_mul _ _]
    exact fibre_mass dk flat b h p
  have eq : n * d = dk.N := by
    have e := (eq_div_iff (show (d : ℚ) ≠ 0 by positivity)).mp mass
    exact_mod_cast e
  change n = dk.N / d
  exact (Nat.mul_div_cancel n pos).symm.trans (congrArg (fun x => x / d) eq)

#print axioms fibre_mass
#print axioms seed_fibre_mass
#print axioms fibre_card
end Marginal

section PosteriorDecoder

open _root_.Alias29.Digest (Answer)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab)

variable {B S A K X : Type} {D : Finset Query}
variable [Fintype S] [Fintype A] [Fintype K] [Fintype X]
variable (usable : B → Tables D → S → Bool)
variable (decode : B → Tables D → S → BitVec 256 → Option Answer)
variable (words : B → Tables D → Salt × Message → BitVec 256)

/-- Posterior weights on each base and ordinary table. -/
def posteriorKernel : B → Tables D → S × A × K × X × Option FibTab → ℚ :=
  fun b h => posteriorProductWt (usable b h) (decode b h) (words b h)

variable [Nonempty S] [Nonempty A] [Nonempty K] [Nonempty X]

/-- Decode the normalized posterior with one slot count across all bases and tables. -/
def posteriorDecodedKernel [Fintype B] :
    DecodedKernel (posteriorKernel (A := A) (K := K) (X := X) usable decode words) :=
  mkDecodedKernel _
    (fun b h x => posteriorProductWt_nonneg (usable b h) (decode b h) (words b h) x)
    (fun b h => posteriorProductWt_sum_one (usable b h) (decode b h) (words b h))

/-- The decoded posterior has the seed/salt marginal used in the Room construction. -/
theorem posteriorKernel_flat :
    Marginal.Flat (posteriorKernel (A := A) (K := K) (X := X) usable decode words) :=
  fun b h s a => posteriorProductWt_seed_salt_mass (usable b h) (decode b h) (words b h) s a

#print axioms posteriorDecodedKernel
#print axioms posteriorKernel_flat

end PosteriorDecoder
end
end Uniform2752.Reader.ConcreteKernel
