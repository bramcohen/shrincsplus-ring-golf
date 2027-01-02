import Uniform2752NonceInstalledPosterior
import ReaderPosteriorPaid2752

/-! Fixed-seed mass for the installed posterior. See ReaderPosteriorSeedEvent2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Finset ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open _root_.Uniform2752.Reader.ConcreteKernel
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab DigTab Starts start)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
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

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

def targetDecoder (raw : RawTable) (h : Tables (domain a Q)) :=
  decoderP point2752 (quietScan (normalizedCarry a Q raw h)) (decisions (bank a Q) (paidBase (bank a Q) input) h)

theorem targetDecoder_normalizedShift (raw : RawTable) (h : Tables (domain a Q)) (seed : SeedWords) :
    targetDecoder a Q input raw (normalizedShift a Q raw seed h) = rowDecoder a Q input raw h seed := by
  unfold targetDecoder rowDecoder rowDecisions
  rw [normalizedCarry_shift]

private abbrev auxiliaryWeight : ℚ :=
  ((Fintype.card SeedWords : ℚ) * (Fintype.card SaltWords : ℚ) *
    (Fintype.card SecretKey : ℚ) * (Fintype.card (↥msgCoordinates → BitVec 256) : ℚ))⁻¹

theorem seed_mass (raw : RawTable) (target : Tables (domain a Q)) (seed : SeedWords)
    (salt : SaltWords) (sk : SecretKey) (fib : FibTab) (obs : DigTab)
    (live : usable (decisions (bank a Q) (paidBase (bank a Q) input) target)) :
    let dec := targetDecoder a Q input raw target
    (∑ p : (↥msgCoordinates → BitVec 256) × Tables (domain a Q),
      if spliceMsg (normalizedShift a Q raw seed p.2) p.1 = target then
        if (fun rm => dec (observedWords a Q p.2 rm)) = obs then
          kernel a Q input raw p.2 (seed, salt, sk, p.1, some fib)
        else 0
      else 0) =
      auxiliaryWeight *
        (sfWeight dec fib * ∏ rm : Salt × Message, ((univ.filter fun w => dec w = obs rm).card : ℚ)) := by
  let dec := targetDecoder a Q input raw target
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
    _ = ∑ p : (↥msgCoordinates → BitVec 256) × Tables (domain a Q),
        if spliceMsg p.2 p.1 = target then weight (observedWords a Q p.2) else 0 := by
      let moved := Equiv.prodCongr (Equiv.refl (↥msgCoordinates → BitVec 256)) (normalizedShift a Q raw seed)
      refine Fintype.sum_equiv moved _ _ fun p => ?_
      let g := normalizedShift a Q raw seed p.2
      change (if spliceMsg g p.1 = target then
        if (fun rm => dec (observedWords a Q p.2 rm)) = obs then
          kernel a Q input raw p.2 (seed, salt, sk, p.1, some fib)
        else 0 else 0) =
        if spliceMsg g p.1 = target then weight (observedWords a Q g) else 0
      have wordsEq : observedWords a Q g = observedWords a Q p.2 :=
        observedWords_normalizedShift a Q raw p.2 seed
      rw [wordsEq]
      by_cases tag : spliceMsg g p.1 = target
      · have same : decisions (bank a Q) (paidBase (bank a Q) input) g =
            decisions (bank a Q) (paidBase (bank a Q) input) target :=
          (paidDecisions_spliceMsg (bank a Q) input g p.1).symm.trans
            (congrArg (decisions (bank a Q) (paidBase (bank a Q) input)) tag)
        have good : decide (usable (rowDecisions a Q input raw p.2 seed)) = true := by
          change decide (usable (decisions (bank a Q) (paidBase (bank a Q) input) g)) = true
          rw [same]
          simp [live]
        have decoderEq : targetDecoder a Q input raw g = dec := by
          have carryEq : normalizedCarry a Q raw g = normalizedCarry a Q raw target :=
            (normalizedCarry_splice a Q raw g p.1).symm.trans
              (congrArg (normalizedCarry a Q raw) tag)
          change targetDecoder a Q input raw g = targetDecoder a Q input raw target
          simp only [targetDecoder, carryEq, same]
        have pointMass :
            kernel a Q input raw p.2 (seed, salt, sk, p.1, some fib) =
              auxiliaryWeight * posteriorWt dec (observedWords a Q p.2) fib := by
          unfold kernel Uniform2752.Reader.ConcreteKernel.posteriorKernel
          rw [posteriorProductWt_some _ _ _ seed salt sk p.1 fib good,
            ← targetDecoder_normalizedShift a Q input raw p.2 seed]
          change auxiliaryWeight * posteriorWt (targetDecoder a Q input raw g)
            (observedWords a Q p.2) fib = _
          rw [decoderEq]
        simp only [if_pos tag, weight, pointMass]
      · simp only [if_neg tag]
    _ = _ := spliceMsg_sum_words (fun rm => messages a Q rm.1 rm.2) target weight
    _ = _ := wordsMass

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

theorem seed_start_fraction
    (raw : RawTable) (target : Tables (domain a Q)) (seed : SeedWords) (sk : SecretKey)
    (fib : FibTab) (r : Starts) (obs : DigTab)
    (live : usable (decisions (bank a Q) (paidBase (bank a Q) input) target)) :
    let dec := targetDecoder a Q input raw target
    (∑ salt : {s : SaltWords // (fun m => start (s m)) = r},
      ∑ p : (↥msgCoordinates → BitVec 256) × Tables (domain a Q),
        if spliceMsg (normalizedShift a Q raw seed p.2) p.1 = target then
          if (fun rm => dec (observedWords a Q p.2 rm)) = obs then
            kernel a Q input raw p.2 (seed, salt.val, sk, p.1, some fib)
          else 0
        else 0) / (Fintype.card (Tables (domain a Q)) : ℚ) =
      (Fintype.card SeedWords : ℚ)⁻¹ *
        (Fintype.card SecretKey : ℚ)⁻¹ * (Fintype.card (Tables (domain a Q)) : ℚ)⁻¹ *
        (Fintype.card Starts : ℚ)⁻¹ * sfWeight dec fib *
        ∏ rm : Salt × Message,
          (((univ.filter fun w => dec w = obs rm).card : ℚ) / Fintype.card (BitVec 256)) := by
  let dec := targetDecoder a Q input raw target
  let SaltFiber := {s : SaltWords // (fun m => start (s m)) = r}
  let fiberProduct := ∏ rm : Salt × Message, ((univ.filter fun w => dec w = obs rm).card : ℚ)
  have seedNe : (Fintype.card SeedWords : ℚ) ≠ 0 := by positivity
  have saltNe : (Fintype.card SaltWords : ℚ) ≠ 0 := by positivity
  have secretNe : (Fintype.card SecretKey : ℚ) ≠ 0 := by positivity
  have dummyNe : (Fintype.card (↥msgCoordinates → BitVec 256) : ℚ) ≠ 0 := by positivity
  have tablesNe : (Fintype.card (Tables (domain a Q)) : ℚ) ≠ 0 := by positivity
  have perSalt (salt : SaltFiber) :
      (∑ p : (↥msgCoordinates → BitVec 256) × Tables (domain a Q),
        if spliceMsg (normalizedShift a Q raw seed p.2) p.1 = target then
          if (fun rm => dec (observedWords a Q p.2 rm)) = obs then
            kernel a Q input raw p.2 (seed, salt.val, sk, p.1, some fib)
          else 0
        else 0) =
        auxiliaryWeight * (sfWeight dec fib * fiberProduct) :=
    seed_mass a Q input raw target seed salt.val sk fib obs live
  change (∑ salt : SaltFiber,
    ∑ p : (↥msgCoordinates → BitVec 256) × Tables (domain a Q),
      if spliceMsg (normalizedShift a Q raw seed p.2) p.1 = target then
        if (fun rm => dec (observedWords a Q p.2 rm)) = obs then
          kernel a Q input raw p.2 (seed, salt.val, sk, p.1, some fib)
        else 0
      else 0) / (Fintype.card (Tables (domain a Q)) : ℚ) = _
  simp only [perSalt, sum_const, nsmul_eq_mul, card_univ]
  calc
    _ = (Fintype.card SeedWords : ℚ)⁻¹ * (Fintype.card SecretKey : ℚ)⁻¹ *
          (Fintype.card (Tables (domain a Q)) : ℚ)⁻¹ *
          ((Fintype.card SaltFiber : ℚ) / Fintype.card SaltWords) *
          sfWeight dec fib * (fiberProduct / Fintype.card (↥msgCoordinates → BitVec 256)) := by
        unfold auxiliaryWeight
        field_simp [seedNe, saltNe, secretNe, dummyNe, tablesNe] <;> ring
    _ = _ := by
      change (Fintype.card SeedWords : ℚ)⁻¹ *
        (Fintype.card SecretKey : ℚ)⁻¹ * (Fintype.card (Tables (domain a Q)) : ℚ)⁻¹ *
        ((Fintype.card {s : SaltWords // (fun m => start (s m)) = r} : ℚ) /
          Fintype.card SaltWords) *
        sfWeight dec fib * (fiberProduct / Fintype.card (↥msgCoordinates → BitVec 256)) = _
      unfold fiberProduct
      rw [start_table_fiber_fraction, digest_fraction]

#print axioms targetDecoder
#print axioms targetDecoder_normalizedShift
#print axioms seed_mass
#print axioms seed_start_fraction
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
