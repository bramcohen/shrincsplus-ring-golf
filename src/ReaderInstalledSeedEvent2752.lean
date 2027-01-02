import ReaderInstalledSeedMass2752
import ReaderPosteriorCount2752

/-! Exact event cardinality for the installed decoder. See ReaderPosteriorSeedEvent2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Finset ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open _root_.Uniform2752.Reader.ConcreteKernel
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab DigTab Starts start)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords SaltWords)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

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

theorem table_event_fraction {B X : Type} [Fintype B] [Fintype X]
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

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

variable (raw : RawTable) (target : Tables (domain a Q)) (sk : SecretKey)
    (fib : FibTab) (r : Starts) (obs : DigTab)

def outputEvent (h : Tables (domain a Q)) (x : Payload) : Prop :=
  x.2.2.1 = sk ∧ x.2.2.2.2 = some fib ∧ (fun m => start (x.2.1 m)) = r ∧
    spliceMsg (normalizedShift a Q raw x.1 h) x.2.2.2.1 = target ∧
    (fun rm => targetDecoder a Q input raw target (observedWords a Q h rm)) = obs

theorem seed_output_event_fraction (seed : SeedWords)
    (live : usable (decisions (bank a Q) (paidBase (bank a Q) input) target)) :
    let dk := decoded a Q input
    let dec := targetDecoder a Q input raw target
    (Fintype.card {p : Tables (domain a Q) × Fin dk.N //
      outputEvent a Q input raw target sk fib r obs
        p.1 (dk.dec raw p.1 p.2) ∧ (dk.dec raw p.1 p.2).1 = seed} : ℚ) /
      ((Fintype.card (Tables (domain a Q)) : ℚ) * dk.N) =
      (Fintype.card SeedWords : ℚ)⁻¹ *
        (Fintype.card SecretKey : ℚ)⁻¹ * (Fintype.card (Tables (domain a Q)) : ℚ)⁻¹ *
        (Fintype.card Starts : ℚ)⁻¹ * sfWeight dec fib *
        ∏ rm : Salt × Message,
          (((univ.filter fun w => dec w = obs rm).card : ℚ) / Fintype.card (BitVec 256)) := by
  let dk := decoded a Q input
  let dec := targetDecoder a Q input raw target
  let event (h : Tables (domain a Q)) (x : Payload) :=
    outputEvent a Q input raw target sk fib r obs h x ∧ x.1 = seed
  let SaltFiber := {s : SaltWords // (fun m => start (s m)) = r}
  let Pair := (↥msgCoordinates → BitVec 256) × Tables (domain a Q)
  let checks (p : Pair) :=
    spliceMsg (normalizedShift a Q raw seed p.2) p.1 = target ∧
      (fun rm => dec (observedWords a Q p.2 rm)) = obs
  let rowWeight := kernel a Q input raw
  let packed :
      (Σ h : Tables (domain a Q), {x : Payload // event h x}) ≃
        (Σ _ : SaltFiber, {p : Pair // checks p}) :=
    { toFun := fun t =>
        ⟨⟨t.2.val.2.1, t.2.property.1.2.2.1⟩,
          ⟨(t.2.val.2.2.2.1, t.1), by
            simpa only [t.2.property.2] using t.2.property.1.2.2.2⟩⟩
      invFun := fun t =>
        ⟨t.2.val.2, ⟨(seed, t.1.val, sk, t.2.val.1, some fib),
          ⟨rfl, rfl, t.1.property, t.2.property⟩, rfl⟩⟩
      left_inv := by
        rintro ⟨h, ⟨⟨s, salt, key, dummy, opt⟩, ⟨hk, hf, hs, ht, ho⟩, he⟩⟩
        change key = sk at hk
        change opt = some fib at hf
        change s = seed at he
        subst s
        subst key
        subst opt
        rfl
      right_inv := by
        rintro ⟨⟨salt, hs⟩, ⟨⟨dummy, h⟩, hh⟩⟩
        rfl }
  have reindex :
      (∑ h : Tables (domain a Q), ∑ x : {x : Payload // event h x}, rowWeight h x.val) =
        ∑ salt : SaltFiber, ∑ p : {p : Pair // checks p},
          rowWeight p.val.2 (seed, salt.val, sk, p.val.1, some fib) := by
    calc
      _ = ∑ t : Σ h : Tables (domain a Q), {x : Payload // event h x}, rowWeight t.1 t.2.val := by
        rw [Fintype.sum_sigma]
      _ = ∑ t : Σ _ : SaltFiber, {p : Pair // checks p},
          rowWeight t.2.val.2 (seed, t.1.val, sk, t.2.val.1, some fib) := by
        refine Fintype.sum_equiv packed _ _ ?_
        rintro ⟨h, ⟨⟨s, salt, key, dummy, opt⟩, ⟨hk, hf, hs, ht, ho⟩, he⟩⟩
        change key = sk at hk
        change opt = some fib at hf
        change s = seed at he
        subst s
        subst key
        subst opt
        rfl
      _ = _ := by rw [Fintype.sum_sigma]
  have asConditional (salt : SaltFiber) :
      (∑ p : {p : Pair // checks p}, rowWeight p.val.2 (seed, salt.val, sk, p.val.1, some fib)) =
      ∑ p : Pair,
        if spliceMsg (normalizedShift a Q raw seed p.2) p.1 = target then
          if (fun rm => dec (observedWords a Q p.2 rm)) = obs then
            rowWeight p.2 (seed, salt.val, sk, p.1, some fib)
          else 0
        else 0 := by
    calc
      _ = ∑ p ∈ univ.filter checks, rowWeight p.2 (seed, salt.val, sk, p.1, some fib) := by
        symm
        apply sum_subtype
        intro p
        simp
      _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun p _ => ?_
        by_cases splice : spliceMsg (normalizedShift a Q raw seed p.2) p.1 = target <;>
          by_cases observe : (fun rm => dec (observedWords a Q p.2 rm)) = obs <;>
          simp [checks, splice, observe]
  change (Fintype.card {p : Tables (domain a Q) × Fin dk.N // event p.1 (dk.dec raw p.1 p.2)} : ℚ) /
    ((Fintype.card (Tables (domain a Q)) : ℚ) * dk.N) = _
  rw [table_event_fraction dk raw event]
  change (∑ h : Tables (domain a Q), ∑ x : {x : Payload // event h x}, rowWeight h x.val) /
    (Fintype.card (Tables (domain a Q)) : ℚ) = _
  rw [reindex]
  simp_rw [asConditional]
  exact seed_start_fraction a Q input raw target seed sk fib r obs live

#print axioms fixed_ticket_fraction
#print axioms table_event_fraction
#print axioms seed_output_event_fraction
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
