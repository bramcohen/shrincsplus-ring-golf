import ReaderPosteriorRowFraction2752
import Uniform2752ReaderSource
import Uniform2754StatusKeyed

/-! The normalized fresh count in the probability form of the reader interface. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.U2752 (legacy2752 SignerLog)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Images (RawTable Bank)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab msg tab decodeLaw)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (Slot castQ gameAt optionsAt)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reuse.Mask.LogRows (failure)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses
  (probOutput_tab saltP saltP_prob decP decP_prob)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

private theorem start_table_probability (r : Starts) :
    Pr[= r | tab (fun _ : Message => ($ᵗ Salt : ProbComp Salt))] =
      castQ ((Fintype.card Starts : ℚ)⁻¹) := by
  have pointProduct :
      (∏ m : Message, Pr[= r m | ($ᵗ Salt : ProbComp Salt)]) =
        ∏ m : Message, ENNReal.ofReal (saltP m (r m) : ℝ) :=
    prod_congr rfl fun m _ => saltP_prob m (r m)
  have weights :
      (∏ m : Message, saltP m (r m)) = (Fintype.card Starts : ℚ)⁻¹ := by
    change (∏ _ : Message, (Fintype.card Salt : ℚ)⁻¹) =
      (Fintype.card (Message → Salt) : ℚ)⁻¹
    simp only [prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]
  rw [probOutput_tab, pointProduct, castQ,
    ← ENNReal.ofReal_prod_of_nonneg (fun m _ =>
      Rat.cast_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _) : 0 ≤ saltP m (r m))),
    ← Rat.cast_prod, weights]

private theorem digest_table_probability (dec : BitVec 256 → Option Answer) (obs : DigTab) :
    Pr[= obs | tab (fun _ : Salt × Message => decodeLaw dec)] =
      castQ (∏ rm : Salt × Message, decP dec rm (obs rm)) := by
  have pointProduct :
      (∏ rm : Salt × Message, Pr[= obs rm | decodeLaw dec]) =
        ∏ rm : Salt × Message, ENNReal.ofReal (decP dec rm (obs rm) : ℝ) :=
    prod_congr rfl fun rm _ => decP_prob dec rm (obs rm)
  rw [probOutput_tab, pointProduct, castQ,
    ← ENNReal.ofReal_prod_of_nonneg (fun rm _ =>
      Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) :
        0 ≤ decP dec rm (obs rm))),
    ← Rat.cast_prod]

variable {D : Finset Query}
    (hb : Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (readCarry : RawTable → Tables D → Carry point2752)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (a : Adversary SignerLog.sub.sizes)
    (b : (posteriorTags hb input readCarry a).B)

theorem posterior_row_probability (r : Starts) (obs : DigTab) :
    let key := posteriorTagData hb input readCarry a b
    let dec := posteriorDecoderAt hb input readCarry key.1 key.2.2.1
    let E := PosteriorRows hb input readCarry book present a
    castQ (((univ.filter fun e : E =>
      posteriorTagRow hb input readCarry book present a e = some b ∧
        posteriorObsHead hb input readCarry book present a e = (r, obs)).card : ℚ) /
      (Fintype.card E : ℚ)) =
      castQ ((posteriorTags hb input readCarry a).w b) *
        Pr[= r | tab (fun _ : Message => ($ᵗ Salt : ProbComp Salt))] *
        Pr[= obs | tab (fun _ : Salt × Message => decodeLaw dec)] := by
  let E := PosteriorRows hb input readCarry book present a
  let same (e : E) := posteriorTagRow hb input readCarry book present a e = some b ∧
    posteriorObsHead hb input readCarry book present a e = (r, obs)
  let filterEquiv : ↥(univ.filter same) ≃ {e : E // same e} :=
    (Equiv.refl E).subtypeEquiv fun _ => by simp
  change castQ (((univ.filter same).card : ℚ) / (Fintype.card E : ℚ)) = _
  rw [← Fintype.card_coe, Fintype.card_congr filterEquiv]
  change castQ ((Fintype.card {e : E // posteriorTagRow hb input readCarry book present a e =
    some b ∧ posteriorObsHead hb input readCarry book present a e = (r, obs)} : ℚ) /
      (Fintype.card E : ℚ)) = _
  rw [posterior_row_fraction hb input readCarry a b book present r obs,
    start_table_probability, digest_table_probability]
  have nonnegWeight : 0 ≤ ((posteriorTags hb input readCarry a).w b : ℝ) :=
    Rat.cast_nonneg.mpr ((posteriorTags hb input readCarry a).w_nn b)
  have nonnegStart : 0 ≤ (((Fintype.card Starts : ℚ)⁻¹ : ℚ) : ℝ) := by positivity
  simp only [castQ, decP, Rat.cast_mul]
  rw [ENNReal.ofReal_mul (mul_nonneg nonnegWeight nonnegStart),
    ENNReal.ofReal_mul nonnegWeight]

theorem posterior_row_probability_of_slot (Q : ℕ)
    (z : Option (posteriorTags hb input readCarry a).B → Slot (Q - 2))
    (hu : ∀ k, (posteriorTags hb input readCarry a).live k →
      usable (failure hb (paidBase hb input) k))
    (aligned : let key := posteriorTagData hb input readCarry a b
      (z (some b)).input = posteriorScan readCarry key.1 key.2.2.1)
    (r : Starts) (obs : DigTab) :
    let T := posteriorTags hb input readCarry a
    let F := failure hb (paidBase hb input)
    let E := PosteriorRows hb input readCarry book present a
    castQ (((univ.filter fun e : E =>
      posteriorTagRow hb input readCarry book present a e = some b ∧
        posteriorObsHead hb input readCarry book present a e = (r, obs)).card : ℚ) /
      (Fintype.card E : ℚ)) =
      castQ (T.w b) *
        Pr[= r | tab (fun _ : Message => (config (gameAt F T Q z hu b)).r0Dist)] *
        Pr[= obs | tab (fun _ : Salt × Message => optionsAt F T Q z b)] := by
  let T := posteriorTags hb input readCarry a
  let F := failure hb (paidBase hb input)
  let key := posteriorTagData hb input readCarry a b
  have hstart : (config (gameAt F T Q z hu b)).r0Dist = ($ᵗ Salt : ProbComp Salt) := rfl
  have hoptions : optionsAt F T Q z b =
      decodeLaw (posteriorDecoderAt hb input readCarry key.1 key.2.2.1) := by
    unfold optionsAt posteriorDecoderAt
    rw [aligned] <;> rfl
  change _ = castQ (T.w b) *
    Pr[= r | tab (fun _ : Message => (config (gameAt F T Q z hu b)).r0Dist)] *
    Pr[= obs | tab (fun _ : Salt × Message => optionsAt F T Q z b)]
  rw [hstart, hoptions]
  exact posterior_row_probability hb input readCarry book present a b r obs

#print axioms posterior_row_probability
#print axioms posterior_row_probability_of_slot
end
end Uniform2752.Reader.ConcreteKernel
