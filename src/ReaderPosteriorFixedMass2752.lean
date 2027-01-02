import ReaderPosteriorTags2752

/-! The weighted posterior sum for a fixed fresh tag and observation.
See ReaderPosteriorFixedMass2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Images (RawTable Bank)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab DigTab Starts msg start)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.QuarterShift (phiShift phiShiftEquiv)
open Uniform2752.Reuse.Mask.LogRows (decisions)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

private abbrev auxiliaryWeight : ℚ :=
  ((Fintype.card PosteriorSeed : ℚ) * (Fintype.card (Message → BitVec 256) : ℚ) *
    (Fintype.card SecretKey : ℚ) * (Fintype.card (↥msgCoordinates → BitVec 256) : ℚ))⁻¹

theorem posterior_one_seed_mass {D : Finset Query}
    (hb : Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (readCarry : RawTable → Tables D → Carry point2752)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (raw : RawTable) (target : Tables D) (seed : PosteriorSeed)
    (salt : Message → BitVec 256)
    (sk : SecretKey) (fib : FibTab) (obs : DigTab)
    (live : posteriorGood hb input target = true) :
    let dec := posteriorDecoderAt hb input readCarry raw target
    (∑ p : (↥msgCoordinates → BitVec 256) × Tables D,
      if spliceMsg (phiShift D book seed p.2) p.1 = target then
        if (fun rm => dec (msgWords present p.2 rm)) = obs then
          posteriorKernel hb input readCarry book present raw p.2 (seed, salt, sk, p.1, some fib)
        else 0
      else 0) =
      auxiliaryWeight *
        (sfWeight dec fib * ∏ rm : Salt × Message, ((univ.filter fun w => dec w = obs rm).card : ℚ)) := by
  let dec := posteriorDecoderAt hb input readCarry raw target
  let weight (words : Salt × Message → BitVec 256) :=
    if (fun rm => dec (words rm)) = obs then auxiliaryWeight * posteriorWt dec words fib else 0
  have wordsMass :
      (∑ words : Salt × Message → BitVec 256, weight words) =
        auxiliaryWeight *
          (sfWeight dec fib * ∏ rm : Salt × Message, ((univ.filter fun w => dec w = obs rm).card : ℚ)) := by
    rw [← posteriorWt_observation_mass dec fib obs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun words _ => ?_
    by_cases hit : (fun rm => dec (words rm)) = obs <;> simp [weight, hit]
  calc
    _ = ∑ p : (↥msgCoordinates → BitVec 256) × Tables D,
        if spliceMsg p.2 p.1 = target then weight (msgWords present p.2) else 0 := by
      let moved := Equiv.prodCongr (Equiv.refl (↥msgCoordinates → BitVec 256))
        (phiShiftEquiv D book seed)
      refine Fintype.sum_equiv moved _ _ fun p => ?_
      let g := phiShift D book seed p.2
      change (if spliceMsg g p.1 = target then
        if (fun rm => dec (msgWords present p.2 rm)) = obs then
          posteriorKernel hb input readCarry book present raw p.2 (seed, salt, sk, p.1, some fib)
        else 0 else 0) =
        if spliceMsg g p.1 = target then weight (msgWords present g) else 0
      rw [show msgWords present g = msgWords present p.2 from msgWords_phiShift present book seed p.2]
      by_cases tag : spliceMsg g p.1 = target
      · have decisionsEq : decisions hb (paidBase hb input) g =
            decisions hb (paidBase hb input) target :=
          (paidDecisions_spliceMsg hb input g p.1).symm.trans
            (congrArg (decisions hb (paidBase hb input)) tag)
        have good : posteriorGood hb input g = true := by
          unfold posteriorGood
          rw [decisionsEq]
          exact live
        have decoderEq : posteriorDecoderAt hb input readCarry raw g = dec :=
          (posteriorDecoderAt_spliceMsg hb input readCarry raw g p.1).symm.trans
            (congrArg (posteriorDecoderAt hb input readCarry raw) tag)
        have mass :
            posteriorKernel hb input readCarry book present raw p.2 (seed, salt, sk, p.1, some fib) =
              auxiliaryWeight * posteriorWt dec (msgWords present p.2) fib := by
          unfold posteriorKernel
          rw [posteriorProductWt_some _ _ _ seed salt sk p.1 fib good]
          change auxiliaryWeight * posteriorWt
            (posteriorDecoderAt hb input readCarry raw g) (msgWords present p.2) fib = _
          rw [decoderEq]
        simp only [if_pos tag, weight, mass]
      · simp only [if_neg tag]
    _ = _ := spliceMsg_sum_words present target weight
    _ = _ := wordsMass

theorem posterior_fixed_mass {D : Finset Query}
    (hb : Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (readCarry : RawTable → Tables D → Carry point2752)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (raw : RawTable) (target : Tables D) (salt : Message → BitVec 256)
    (sk : SecretKey) (fib : FibTab) (obs : DigTab)
    (live : posteriorGood hb input target = true) :
    let dec := posteriorDecoderAt hb input readCarry raw target
    (∑ seed : PosteriorSeed, ∑ p : (↥msgCoordinates → BitVec 256) × Tables D,
      if spliceMsg (phiShift D book seed p.2) p.1 = target then
        if (fun rm => dec (msgWords present p.2 rm)) = obs then
          posteriorKernel hb input readCarry book present raw p.2 (seed, salt, sk, p.1, some fib)
        else 0
      else 0) =
      (Fintype.card PosteriorSeed : ℚ) * (auxiliaryWeight *
        (sfWeight dec fib * ∏ rm : Salt × Message, ((univ.filter fun w => dec w = obs rm).card : ℚ))) := by
  have oneSeed (seed : PosteriorSeed) :=
    posterior_one_seed_mass hb input readCarry book present raw target seed salt sk fib obs live
  simp only [oneSeed,
    sum_const, nsmul_eq_mul, card_univ]

private theorem digest_fraction (dec : BitVec 256 → Option Answer) (obs : DigTab) :
    (∏ rm : Salt × Message, ((univ.filter fun w => dec w = obs rm).card : ℚ)) /
      (Fintype.card (↥msgCoordinates → BitVec 256) : ℚ) =
      ∏ rm : Salt × Message,
        (((univ.filter fun w => dec w = obs rm).card : ℚ) / Fintype.card (BitVec 256)) := by
  let words : (↥msgCoordinates → BitVec 256) ≃ (Salt × Message → BitVec 256) :=
    { toFun := fun f rm => f (msgIndex rm)
      invFun := fun f q => f (msgIndex.symm q)
      left_inv := fun f => funext fun q => congrArg f (msgIndex.apply_symm_apply q)
      right_inv := fun f => funext fun rm => congrArg f (msgIndex.symm_apply_apply rm) }
  have card : (Fintype.card (↥msgCoordinates → BitVec 256) : ℚ) =
      ∏ _ : Salt × Message, (Fintype.card (BitVec 256) : ℚ) := by
    rw [Fintype.card_congr words, Fintype.card_fun, Nat.cast_pow, Finset.prod_const, card_univ]
  rw [card, ← Finset.prod_div_distrib]

theorem posterior_fixed_start_fraction {D : Finset Query}
    (hb : Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (readCarry : RawTable → Tables D → Carry point2752)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (raw : RawTable) (target : Tables D) (sk : SecretKey)
    (fib : FibTab) (r : Starts) (obs : DigTab)
    (live : posteriorGood hb input target = true) :
    let dec := posteriorDecoderAt hb input readCarry raw target
    (∑ salt : {s : Message → BitVec 256 // (fun m => start (s m)) = r},
      ∑ seed : PosteriorSeed, ∑ p : (↥msgCoordinates → BitVec 256) × Tables D,
        if spliceMsg (phiShift D book seed p.2) p.1 = target then
          if (fun rm => dec (msgWords present p.2 rm)) = obs then
            posteriorKernel hb input readCarry book present raw p.2 (seed, salt.val, sk, p.1, some fib)
          else 0
        else 0) / (Fintype.card (Tables D) : ℚ) =
      (Fintype.card SecretKey : ℚ)⁻¹ * (Fintype.card (Tables D) : ℚ)⁻¹ *
        (Fintype.card Starts : ℚ)⁻¹ * sfWeight dec fib *
        ∏ rm : Salt × Message,
          (((univ.filter fun w => dec w = obs rm).card : ℚ) / Fintype.card (BitVec 256)) := by
  let dec := posteriorDecoderAt hb input readCarry raw target
  let SaltFiber := {s : Message → BitVec 256 // (fun m => start (s m)) = r}
  let fiberProduct := ∏ rm : Salt × Message, ((univ.filter fun w => dec w = obs rm).card : ℚ)
  have seedNe : (Fintype.card PosteriorSeed : ℚ) ≠ 0 := by positivity
  have saltNe : (Fintype.card (Message → BitVec 256) : ℚ) ≠ 0 := by positivity
  have secretNe : (Fintype.card SecretKey : ℚ) ≠ 0 := by positivity
  have dummyNe : (Fintype.card (↥msgCoordinates → BitVec 256) : ℚ) ≠ 0 := by positivity
  have tablesNe : (Fintype.card (Tables D) : ℚ) ≠ 0 := by positivity
  have perSalt (salt : SaltFiber) :
      (∑ seed : PosteriorSeed, ∑ p : (↥msgCoordinates → BitVec 256) × Tables D,
        if spliceMsg (phiShift D book seed p.2) p.1 = target then
          if (fun rm => dec (msgWords present p.2 rm)) = obs then
            posteriorKernel hb input readCarry book present raw p.2 (seed, salt.val, sk, p.1, some fib)
          else 0
        else 0) =
        (Fintype.card PosteriorSeed : ℚ) * (auxiliaryWeight * (sfWeight dec fib * fiberProduct)) :=
    posterior_fixed_mass hb input readCarry book present raw target salt.val sk fib obs live
  change (∑ salt : SaltFiber, ∑ seed : PosteriorSeed,
    ∑ p : (↥msgCoordinates → BitVec 256) × Tables D,
      if spliceMsg (phiShift D book seed p.2) p.1 = target then
        if (fun rm => dec (msgWords present p.2 rm)) = obs then
          posteriorKernel hb input readCarry book present raw p.2 (seed, salt.val, sk, p.1, some fib)
        else 0
      else 0) / (Fintype.card (Tables D) : ℚ) = _
  simp only [perSalt, sum_const, nsmul_eq_mul, card_univ]
  calc
    _ = (Fintype.card SecretKey : ℚ)⁻¹ * (Fintype.card (Tables D) : ℚ)⁻¹ *
          ((Fintype.card SaltFiber : ℚ) / Fintype.card (Message → BitVec 256)) *
          sfWeight dec fib * (fiberProduct / Fintype.card (↥msgCoordinates → BitVec 256)) := by
        unfold auxiliaryWeight
        field_simp [seedNe, saltNe, secretNe, dummyNe, tablesNe] <;> ring
    _ = _ := by
      change (Fintype.card SecretKey : ℚ)⁻¹ * (Fintype.card (Tables D) : ℚ)⁻¹ *
        ((Fintype.card {s : Message → BitVec 256 // (fun m => start (s m)) = r} : ℚ) /
          Fintype.card (Message → BitVec 256)) *
        sfWeight dec fib * (fiberProduct / Fintype.card (↥msgCoordinates → BitVec 256)) = _
      unfold fiberProduct
      rw [start_table_fiber_fraction, digest_fraction]

theorem posterior_fixed_seed_start_fraction {D : Finset Query}
    (hb : Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (readCarry : RawTable → Tables D → Carry point2752)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (raw : RawTable) (target : Tables D) (seed : PosteriorSeed) (sk : SecretKey)
    (fib : FibTab) (r : Starts) (obs : DigTab)
    (live : posteriorGood hb input target = true) :
    let dec := posteriorDecoderAt hb input readCarry raw target
    (∑ salt : {s : Message → BitVec 256 // (fun m => start (s m)) = r},
      ∑ p : (↥msgCoordinates → BitVec 256) × Tables D,
        if spliceMsg (phiShift D book seed p.2) p.1 = target then
          if (fun rm => dec (msgWords present p.2 rm)) = obs then
            posteriorKernel hb input readCarry book present raw p.2 (seed, salt.val, sk, p.1, some fib)
          else 0
        else 0) / (Fintype.card (Tables D) : ℚ) =
      (Fintype.card PosteriorSeed : ℚ)⁻¹ *
        (Fintype.card SecretKey : ℚ)⁻¹ * (Fintype.card (Tables D) : ℚ)⁻¹ *
        (Fintype.card Starts : ℚ)⁻¹ * sfWeight dec fib *
        ∏ rm : Salt × Message,
          (((univ.filter fun w => dec w = obs rm).card : ℚ) / Fintype.card (BitVec 256)) := by
  let dec := posteriorDecoderAt hb input readCarry raw target
  let SaltFiber := {s : Message → BitVec 256 // (fun m => start (s m)) = r}
  let fiberProduct := ∏ rm : Salt × Message, ((univ.filter fun w => dec w = obs rm).card : ℚ)
  have seedNe : (Fintype.card PosteriorSeed : ℚ) ≠ 0 := by positivity
  have saltNe : (Fintype.card (Message → BitVec 256) : ℚ) ≠ 0 := by positivity
  have secretNe : (Fintype.card SecretKey : ℚ) ≠ 0 := by positivity
  have dummyNe : (Fintype.card (↥msgCoordinates → BitVec 256) : ℚ) ≠ 0 := by positivity
  have tablesNe : (Fintype.card (Tables D) : ℚ) ≠ 0 := by positivity
  have perSalt (salt : SaltFiber) :
      (∑ p : (↥msgCoordinates → BitVec 256) × Tables D,
        if spliceMsg (phiShift D book seed p.2) p.1 = target then
          if (fun rm => dec (msgWords present p.2 rm)) = obs then
            posteriorKernel hb input readCarry book present raw p.2 (seed, salt.val, sk, p.1, some fib)
          else 0
        else 0) =
        auxiliaryWeight * (sfWeight dec fib * fiberProduct) :=
    posterior_one_seed_mass hb input readCarry book present raw target seed salt.val sk fib obs live
  change (∑ salt : SaltFiber,
    ∑ p : (↥msgCoordinates → BitVec 256) × Tables D,
      if spliceMsg (phiShift D book seed p.2) p.1 = target then
        if (fun rm => dec (msgWords present p.2 rm)) = obs then
          posteriorKernel hb input readCarry book present raw p.2 (seed, salt.val, sk, p.1, some fib)
        else 0
      else 0) / (Fintype.card (Tables D) : ℚ) = _
  simp only [perSalt, sum_const, nsmul_eq_mul, card_univ]
  calc
    _ = (Fintype.card PosteriorSeed : ℚ)⁻¹ * (Fintype.card SecretKey : ℚ)⁻¹ *
          (Fintype.card (Tables D) : ℚ)⁻¹ *
          ((Fintype.card SaltFiber : ℚ) / Fintype.card (Message → BitVec 256)) *
          sfWeight dec fib * (fiberProduct / Fintype.card (↥msgCoordinates → BitVec 256)) := by
        unfold auxiliaryWeight
        field_simp [seedNe, saltNe, secretNe, dummyNe, tablesNe] <;> ring
    _ = _ := by
      change (Fintype.card PosteriorSeed : ℚ)⁻¹ *
        (Fintype.card SecretKey : ℚ)⁻¹ * (Fintype.card (Tables D) : ℚ)⁻¹ *
        ((Fintype.card {s : Message → BitVec 256 // (fun m => start (s m)) = r} : ℚ) /
          Fintype.card (Message → BitVec 256)) *
        sfWeight dec fib * (fiberProduct / Fintype.card (↥msgCoordinates → BitVec 256)) = _
      unfold fiberProduct
      rw [start_table_fiber_fraction, digest_fraction]

#print axioms posterior_one_seed_mass
#print axioms posterior_fixed_seed_start_fraction
#print axioms posterior_fixed_mass
#print axioms posterior_fixed_start_fraction
end
end Uniform2752.Reader.ConcreteKernel
