import ReaderPosteriorFixedMass2752

/-! Remove unused tickets and count the posterior slots at each table.
See ReaderPosteriorTagEvent2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Images (RawTable Bank)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab DigTab Starts msg start)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2752.Reader.QuarterShift (phiShift)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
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

section OutputEvent
variable {D : Finset Query}
    (hb : Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (readCarry : RawTable → Tables D → Carry point2752)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (raw : RawTable) (target : Tables D) (sk : SecretKey)
    (fib : FibTab) (r : Starts) (obs : DigTab)

def posteriorOutputEvent (h : Tables D) (x : PosteriorValue) : Prop :=
  x.2.2.1 = sk ∧ x.2.2.2.2 = some fib ∧ (fun m => start (x.2.1 m)) = r ∧
    spliceMsg (phiShift D book x.1 h) x.2.2.2.1 = target ∧
    (fun rm => posteriorDecoderAt hb input readCarry raw target (msgWords present h rm)) = obs

theorem posterior_output_event_fraction (live : posteriorGood hb input target = true) :
    let dk := posteriorDecoded hb input readCarry book present
    let dec := posteriorDecoderAt hb input readCarry raw target
    (Fintype.card {p : Tables D × Fin dk.N //
      posteriorOutputEvent hb input readCarry book present raw target sk fib r obs
        p.1 (dk.dec raw p.1 p.2)} : ℚ) /
      ((Fintype.card (Tables D) : ℚ) * dk.N) =
      (Fintype.card SecretKey : ℚ)⁻¹ * (Fintype.card (Tables D) : ℚ)⁻¹ *
        (Fintype.card Starts : ℚ)⁻¹ * sfWeight dec fib *
        ∏ rm : Salt × Message,
          (((univ.filter fun w => dec w = obs rm).card : ℚ) / Fintype.card (BitVec 256)) := by
  let dk := posteriorDecoded hb input readCarry book present
  let dec := posteriorDecoderAt hb input readCarry raw target
  let event := posteriorOutputEvent hb input readCarry book present raw target sk fib r obs
  let SaltFiber := {s : Message → BitVec 256 // (fun m => start (s m)) = r}
  let Pair := (↥msgCoordinates → BitVec 256) × Tables D
  let checks (seed : PosteriorSeed) (p : Pair) :=
    spliceMsg (phiShift D book seed p.2) p.1 = target ∧
      (fun rm => dec (msgWords present p.2 rm)) = obs
  let kernel := posteriorKernel hb input readCarry book present raw
  let packed :
      (Σ h : Tables D, {x : PosteriorValue // event h x}) ≃
        (Σ _ : SaltFiber, Σ seed : PosteriorSeed, {p : Pair // checks seed p}) :=
    { toFun := fun t =>
        ⟨⟨t.2.val.2.1, t.2.property.2.2.1⟩, t.2.val.1,
          ⟨(t.2.val.2.2.2.1, t.1), t.2.property.2.2.2⟩⟩
      invFun := fun t =>
        ⟨t.2.2.val.2, ⟨(t.2.1, t.1.val, sk, t.2.2.val.1, some fib),
          rfl, rfl, t.1.property, t.2.2.property⟩⟩
      left_inv := by
        rintro ⟨h,⟨⟨seed,salt,key,dummy,opt⟩,hk,hf,hs,ht,ho⟩⟩
        change key = sk at hk
        change opt = some fib at hf
        subst key
        subst opt
        rfl
      right_inv := by
        rintro ⟨⟨salt,hs⟩,seed,⟨⟨dummy,h⟩,hh⟩⟩
        rfl }
  have reindex :
      (∑ h : Tables D, ∑ x : {x : PosteriorValue // event h x}, kernel h x.val) =
        ∑ salt : SaltFiber, ∑ seed : PosteriorSeed, ∑ p : {p : Pair // checks seed p},
          kernel p.val.2 (seed, salt.val, sk, p.val.1, some fib) := by
    calc
      _ = ∑ t : Σ h : Tables D, {x : PosteriorValue // event h x}, kernel t.1 t.2.val := by
        rw [Fintype.sum_sigma]
      _ = ∑ t : Σ _ : SaltFiber, Σ seed : PosteriorSeed, {p : Pair // checks seed p},
          kernel t.2.2.val.2 (t.2.1, t.1.val, sk, t.2.2.val.1, some fib) := by
        refine Fintype.sum_equiv packed _ _ ?_
        rintro ⟨h,⟨⟨seed,salt,key,dummy,opt⟩,hk,hf,hs,ht,ho⟩⟩
        change key = sk at hk
        change opt = some fib at hf
        subst key
        subst opt
        rfl
      _ = _ := by
        rw [Fintype.sum_sigma]
        simp_rw [Fintype.sum_sigma]
  have asConditional (salt : SaltFiber) (seed : PosteriorSeed) :
      (∑ p : {p : Pair // checks seed p}, kernel p.val.2 (seed, salt.val, sk, p.val.1, some fib)) =
      ∑ p : Pair,
        if spliceMsg (phiShift D book seed p.2) p.1 = target then
          if (fun rm => dec (msgWords present p.2 rm)) = obs then
            kernel p.2 (seed, salt.val, sk, p.1, some fib)
          else 0
        else 0 := by
    calc
      _ = ∑ p ∈ univ.filter (checks seed), kernel p.2 (seed, salt.val, sk, p.1, some fib) := by
        symm
        apply sum_subtype
        intro p
        simp
      _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun p _ => ?_
        by_cases splice : spliceMsg (phiShift D book seed p.2) p.1 = target <;>
          by_cases observe : (fun rm => dec (msgWords present p.2 rm)) = obs <;>
          simp [checks, splice, observe]
  change (Fintype.card {p : Tables D × Fin dk.N // event p.1 (dk.dec raw p.1 p.2)} : ℚ) /
    ((Fintype.card (Tables D) : ℚ) * dk.N) = _
  rw [dk.table_event_fraction raw event]
  change (∑ h : Tables D, ∑ x : {x : PosteriorValue // event h x}, kernel h x.val) /
    (Fintype.card (Tables D) : ℚ) = _
  rw [reindex]
  simp_rw [asConditional]
  exact posterior_fixed_start_fraction hb input readCarry book present raw target sk fib r obs live

end OutputEvent

#print axioms fixed_ticket_fraction
#print axioms DecodedKernel.table_event_fraction
#print axioms posterior_output_event_fraction
end
end Uniform2752.Reader.ConcreteKernel
