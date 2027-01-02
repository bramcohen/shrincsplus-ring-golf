import ReaderInstalledSeedEvent2752
import Uniform2752ReaderSource
import Uniform2754StatusKeyed

/-! Probability form of the installed fixed-seed count. See ReaderPosteriorSeedEvent2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Alias29.U2754.Images (RawTable unpackCoefficients)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses
  (probOutput_tab saltP saltP_prob decP decP_prob)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab FibTab tab decodeLaw)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (Slot gameAt optionsAt quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open DirectColumn (SeedWords)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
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

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
  {J Z : Type} [Fintype Z] [DecidableEq J] (T : Tags J Z)

def seedTagMass (raw : RawTable) (target : Tables (domain a Q)) (sk : SecretKey)
    (fib : FibTab) (coin : (coinSample a).I) : ℚ :=
  rawMass unpackCoefficients raw * (coinSample a).law.wt coin *
    (Fintype.card SeedWords : ℚ)⁻¹ * (Fintype.card SecretKey : ℚ)⁻¹ *
    (Fintype.card (Tables (domain a Q)) : ℚ)⁻¹ * sfWeight (targetDecoder a Q input raw target) fib

variable (raw : RawTable) (target : Tables (domain a Q)) (sk : SecretKey)
  (fib : FibTab) (coin : (coinSample a).I) (seed : SeedWords) (r : Starts) (obs : DigTab)

def rowEvent (e : Rows T a (domain a Q) (Fin (decoded a Q input).N)) : Prop :=
  let x := (decoded a Q input).dec raw e.2.2.1 e.2.2.2.2
  e.2.1.1 = raw ∧ e.2.2.2.1.1 = coin ∧
    outputEvent a Q input raw target sk fib r obs e.2.2.1 x ∧ x.1 = seed

variable [Nonempty (Tickets T.p)]

theorem row_event_fraction (live : usable (decisions (bank a Q) (paidBase (bank a Q) input) target)) :
    let E := Rows T a (domain a Q) (Fin (decoded a Q input).N)
    let dec := targetDecoder a Q input raw target
    (Fintype.card {e : E // rowEvent a Q input T raw target sk fib coin seed r obs e} : ℚ) /
      Fintype.card E =
      seedTagMass a Q input raw target sk fib coin * (Fintype.card Starts : ℚ)⁻¹ *
        ∏ rm : Salt × Message,
          (((univ.filter fun w => dec w = obs rm).card : ℚ) / Fintype.card (BitVec 256)) := by
  let dk := decoded a Q input
  let event (h : Tables (domain a Q)) (s : Fin dk.N) :=
    outputEvent a Q input raw target sk fib r obs h (dk.dec raw h s) ∧ (dk.dec raw h s).1 = seed
  letI : Nonempty (Fin dk.N) := ⟨⟨0, dk.hN⟩⟩
  have tickets := fixed_ticket_fraction (Base := Tickets T.p)
    (rawMass unpackCoefficients) (raw_nn _) (raw_one _) (coinSample a).law.wt
    (coinSample a).law.pos (coinSample a).law.unit raw coin event
  change _ = seedTagMass a Q input raw target sk fib coin * (Fintype.card Starts : ℚ)⁻¹ * _
  rw [tickets]
  simp only [Fintype.card_fin]
  rw [seed_output_event_fraction a Q input raw target sk fib r obs seed live]
  unfold seedTagMass
  ring

theorem row_event_probability
    (live : usable (decisions (bank a Q) (paidBase (bank a Q) input) target)) :
    let E := Rows T a (domain a Q) (Fin (decoded a Q input).N)
    let dec := targetDecoder a Q input raw target
    castQ (((univ.filter (rowEvent a Q input T raw target sk fib coin seed r obs)).card : ℚ) /
      (Fintype.card E : ℚ)) =
      castQ (seedTagMass a Q input raw target sk fib coin) *
        Pr[= r | tab (fun _ : Message => ($ᵗ Salt : ProbComp Salt))] *
        Pr[= obs | tab (fun _ : Salt × Message => decodeLaw dec)] := by
  let E := Rows T a (domain a Q) (Fin (decoded a Q input).N)
  let event := rowEvent a Q input T raw target sk fib coin seed r obs
  let filterEquiv : ↥(univ.filter event) ≃ {e : E // event e} :=
    (Equiv.refl E).subtypeEquiv fun _ => by simp
  change castQ (((univ.filter event).card : ℚ) / (Fintype.card E : ℚ)) = _
  rw [← Fintype.card_coe, Fintype.card_congr filterEquiv]
  change castQ ((Fintype.card {e : E // rowEvent a Q input T raw target sk fib coin seed r obs e} : ℚ) /
    (Fintype.card E : ℚ)) = _
  rw [row_event_fraction a Q input T raw target sk fib coin seed r obs live,
    start_table_probability, digest_table_probability]
  have massNN : 0 ≤ seedTagMass a Q input raw target sk fib coin := by
    unfold seedTagMass
    have weightsNN := mul_nonneg (raw_nn unpackCoefficients raw) ((coinSample a).law.pos coin)
    have seedNN : 0 ≤ (Fintype.card SeedWords : ℚ)⁻¹ := by positivity
    have secretNN : 0 ≤ (Fintype.card SecretKey : ℚ)⁻¹ := by positivity
    have tableNN : 0 ≤ (Fintype.card (Tables (domain a Q)) : ℚ)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg weightsNN seedNN) secretNN) tableNN)
      (sfWeight_nonneg _ _)
  have massReal : 0 ≤ (seedTagMass a Q input raw target sk fib coin : ℝ) :=
    Rat.cast_nonneg.mpr massNN
  have startNN : 0 ≤ (((Fintype.card Starts : ℚ)⁻¹ : ℚ) : ℝ) := by positivity
  simp only [castQ, decP, Rat.cast_mul]
  rw [ENNReal.ofReal_mul (mul_nonneg massReal startNN), ENNReal.ofReal_mul massReal]

theorem row_event_probability_of_slot
    (F : J → Failures) (z : Option T.B → Slot (Q - 2)) (b : T.B)
    (hu : ∀ k, T.live k → usable (F k))
    (live : usable (decisions (bank a Q) (paidBase (bank a Q) input) target))
    (pointMass : T.w b = seedTagMass a Q input raw target sk fib coin)
    (aligned : (z (some b)).input = quietScan (carryOfTop raw target))
    (failureEq : F (T.tagKey b) = decisions (bank a Q) (paidBase (bank a Q) input) target)
    (active : Rows T a (domain a Q) (Fin (decoded a Q input).N) → Prop)
    (eventEq : ∀ e, active e ↔ rowEvent a Q input T raw target sk fib coin seed r obs e) :
    let E := Rows T a (domain a Q) (Fin (decoded a Q input).N)
    castQ (((univ.filter active).card : ℚ) / (Fintype.card E : ℚ)) =
      castQ (T.w b) *
        Pr[= r | tab (fun _ : Message => (config (gameAt F T Q z hu b)).r0Dist)] *
        Pr[= obs | tab (fun _ : Salt × Message => optionsAt F T Q z b)] := by
  have filters : univ.filter active = univ.filter (rowEvent a Q input T raw target sk fib coin seed r obs) := by
    ext e
    simpa only [mem_filter, mem_univ, true_and] using eventEq e
  have hstart : (config (gameAt F T Q z hu b)).r0Dist = ($ᵗ Salt : ProbComp Salt) := rfl
  have hoptions : optionsAt F T Q z b = decodeLaw (targetDecoder a Q input raw target) := by
    unfold optionsAt targetDecoder
    rw [aligned, failureEq]
  change castQ (((univ.filter active).card : ℚ) /
    (Fintype.card (Rows T a (domain a Q) (Fin (decoded a Q input).N)) : ℚ)) = _
  rw [filters, pointMass, hstart, hoptions]
  exact row_event_probability a Q input T raw target sk fib coin seed r obs live

#print axioms row_event_fraction
#print axioms row_event_probability
#print axioms row_event_probability_of_slot
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
