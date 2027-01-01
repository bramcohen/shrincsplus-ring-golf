import ReaderPosteriorFixedMass2752

/-! Remove unused tickets and count the posterior slots at each table.
See ReaderPosteriorTagEvent2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

private theorem scale_pos {A : Type} [Fintype A] (w : A → ℚ) :
    0 < scale w :=
  Finset.prod_pos fun a _ => (w a).den_pos

theorem fixed_ticket_fraction {Base A I Z E : Type}
    [Fintype Base] [Fintype A] [Fintype I] [Fintype Z] [Fintype E]
    [Nonempty Base] [Nonempty Z] [Nonempty E]
    (rawWt : A → ℚ) (rawNonneg : ∀ raw, 0 ≤ rawWt raw) (rawOne : ∑ raw, rawWt raw = 1)
    (coinWt : I → ℚ) (coinNonneg : ∀ i, 0 ≤ coinWt i) (coinOne : ∑ i, coinWt i = 1)
    (raw : A) (coin : I) (event : Z → E → Prop) :
    (Fintype.card {t : Base × Tickets rawWt × Z × Tickets coinWt × E //
      t.2.1.1 = raw ∧ t.2.2.2.1.1 = coin ∧ event t.2.2.1 t.2.2.2.2} : ℚ) /
      Fintype.card (Base × Tickets rawWt × Z × Tickets coinWt × E) =
      rawWt raw * coinWt coin *
        ((Fintype.card {p : Z × E // event p.1 p.2} : ℚ) /
          ((Fintype.card Z : ℚ) * Fintype.card E)) := by
  let selected :
      {t : Base × Tickets rawWt × Z × Tickets coinWt × E //
        t.2.1.1 = raw ∧ t.2.2.2.1.1 = coin ∧ event t.2.2.1 t.2.2.2.2} ≃
      Base × Fin (copies rawWt raw) × Fin (copies coinWt coin) × {p : Z × E // event p.1 p.2} :=
    { toFun := fun t =>
        (t.val.1, t.property.1 ▸ t.val.2.1.2, t.property.2.1 ▸ t.val.2.2.2.1.2,
          ⟨(t.val.2.2.1, t.val.2.2.2.2), t.property.2.2⟩)
      invFun := fun t =>
        ⟨(t.1, ⟨raw, t.2.1⟩, t.2.2.2.val.1, ⟨coin, t.2.2.1⟩, t.2.2.2.val.2),
          rfl, rfl, t.2.2.2.property⟩
      left_inv := by
        rintro ⟨⟨b,⟨r,i⟩,z,⟨c,j⟩,s⟩,hr,hc,he⟩
        change r = raw at hr
        change c = coin at hc
        subst r
        subst c
        rfl
      right_inv := by
        rintro ⟨b,i,j,⟨⟨z,s⟩,hs⟩⟩
        rfl }
  rw [Fintype.card_congr selected]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [copies_cast rawWt rawNonneg raw, copies_cast coinWt coinNonneg coin,
    tickets_card rawWt rawNonneg rawOne, tickets_card coinWt coinNonneg coinOne]
  have rawScale : (scale rawWt : ℚ) ≠ 0 := by exact_mod_cast (scale_pos rawWt).ne'
  have coinScale : (scale coinWt : ℚ) ≠ 0 := by exact_mod_cast (scale_pos coinWt).ne'
  have baseCard : (Fintype.card Base : ℚ) ≠ 0 := by positivity
  have zCard : (Fintype.card Z : ℚ) ≠ 0 := by positivity
  have eCard : (Fintype.card E : ℚ) ≠ 0 := by positivity
  field_simp [rawScale, coinScale, baseCard, zCard, eCard] <;> ring

theorem DecodedKernel.table_event_fraction {B X : Type} [Fintype B] [Fintype X]
    {D : Finset Query} {kernel : B → Tables D → X → ℚ} (dk : DecodedKernel kernel)
    (raw : B) (event : Tables D → X → Prop) :
    (Fintype.card {p : Tables D × Fin dk.N // event p.1 (dk.dec raw p.1 p.2)} : ℚ) /
      ((Fintype.card (Tables D) : ℚ) * dk.N) =
      (∑ h : Tables D, ∑ x : {x : X // event h x}, kernel raw h x.val) /
        (Fintype.card (Tables D) : ℚ) := by
  let fibers :
      {p : Tables D × Fin dk.N // event p.1 (dk.dec raw p.1 p.2)} ≃
        Σ h : Tables D, {s : Fin dk.N // event h (dk.dec raw h s)} :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr fibers, Fintype.card_sigma, Nat.cast_sum]
  simp_rw [dk.event_count]
  rw [← Finset.mul_sum]
  have slots : (dk.N : ℚ) ≠ 0 := by exact_mod_cast dk.hN.ne'
  have tables : (Fintype.card (Tables D) : ℚ) ≠ 0 := by positivity
  field_simp [slots, tables] <;> ring

#print axioms fixed_ticket_fraction
#print axioms DecodedKernel.table_event_fraction
end
end Uniform2752.Reader.ConcreteKernel
