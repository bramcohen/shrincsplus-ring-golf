import ReaderConcreteKernel2752

/-! Fiber counts for the shifted reader table. See ReaderPosteriorStatements2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {B X S : Type} [Fintype B] [Fintype X] [Fintype S]
    {D : Finset Query} {ker : B → Tables D → X → ℚ}

/-- Sum the complete decoder fibers over the outputs with the requested projection. -/
theorem DecodedKernel.projected_count (dk : DecodedKernel ker)
    (b : B) (h : Tables D) (seed : X → S) (y : S) :
    (Fintype.card {s : Fin dk.N // seed (dk.dec b h s) = y} : ℚ) =
      (dk.N : ℚ) * ∑ x : {x : X // seed x = y}, ker b h x.val := by
  let partition :
      {s : Fin dk.N // seed (dk.dec b h s) = y} ≃
        Σ x : {x : X // seed x = y}, {s : Fin dk.N // dk.dec b h s = x.val} :=
    { toFun := fun s => ⟨⟨dk.dec b h s.val, s.property⟩, ⟨s.val, rfl⟩⟩
      invFun := fun x => ⟨x.2.val, by
        rw [x.2.property]
        exact x.1.property⟩
      left_inv := fun s => Subtype.ext rfl
      right_inv := by
        rintro ⟨⟨x, hx⟩, ⟨s, hs⟩⟩
        subst x
        rfl }
  rw [Fintype.card_congr partition, Fintype.card_sigma, Nat.cast_sum,
    Finset.mul_sum]
  simp only [dk.count]

/-- Uniform seed fibers and a permutation for each seed preserve the table count. -/
theorem DecodedKernel.shifted_table_count [Nonempty S] (dk : DecodedKernel ker)
    (b : B) (seed : X → S) (shift : S → Equiv.Perm (Tables D))
    (good : Tables D → Bool) (l : Bool)
    (marginal : ∀ h y,
      (Fintype.card {s : Fin dk.N // seed (dk.dec b h s) = y} : ℚ) =
        (dk.N : ℚ) / Fintype.card S) :
    Fintype.card {p : Tables D × Fin dk.N //
      good (shift (seed (dk.dec b p.1 p.2)) p.1) = l} =
      Fintype.card {h : Tables D // good h = l} * dk.N := by
  let partition :
      {p : Tables D × Fin dk.N // good (shift (seed (dk.dec b p.1 p.2)) p.1) = l} ≃
        Σ y : S, Σ h : {h : Tables D // good (shift y h) = l},
          {s : Fin dk.N // seed (dk.dec b h.val s) = y} :=
    { toFun := fun p =>
        ⟨seed (dk.dec b p.val.1 p.val.2), ⟨p.val.1, p.property⟩, ⟨p.val.2, rfl⟩⟩
      invFun := fun p => ⟨(p.2.1.val, p.2.2.val), by
        change good (shift (seed (dk.dec b p.2.1.val p.2.2.val)) p.2.1.val) = l
        rw [p.2.2.property]
        exact p.2.1.property⟩
      left_inv := fun p => Subtype.ext rfl
      right_inv := by
        rintro ⟨y, h, ⟨s, hs⟩⟩
        subst y
        rfl }
  have count (y : S) :
      Fintype.card {h : Tables D // good (shift y h) = l} =
        Fintype.card {h : Tables D // good h = l} :=
    Fintype.card_congr ((shift y).subtypeEquiv fun _ => Iff.rfl)
  apply Nat.cast_injective (R := ℚ)
  calc
    _ = ∑ y : S, ∑ h : {h : Tables D // good (shift y h) = l},
        (Fintype.card {s : Fin dk.N // seed (dk.dec b h.val s) = y} : ℚ) := by
      rw [Fintype.card_congr partition]
      simp_rw [Fintype.card_sigma, Nat.cast_sum]
    _ = _ := by
      have positive : (Fintype.card S : ℚ) ≠ 0 := by positivity
      simp only [marginal, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        count, Nat.cast_mul]
      field_simp [positive] <;> ring

#print axioms DecodedKernel.projected_count
#print axioms DecodedKernel.shifted_table_count
end
end Uniform2752.Reader.ConcreteKernel
