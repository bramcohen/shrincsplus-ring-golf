import ReaderInstalledSeedTags2752
import ReaderInstalledSeedProbability2752

/-! The actual installed proposal has the required pointwise row count.
See ReaderPosteriorSeedEvent2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2754.Images (RawTable unpackCoefficients)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves forwardLeaves_pos)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (C F tg)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab tab)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (Slot castQ gameAt optionsAt quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open DirectColumn (SeedWords)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

private theorem prior_eq (raw : RawTable) (sk : SecretKey) :
    _root_.Uniform2752.Reader.Prep.Root.prior unpackCoefficients (raw, sk) =
      rawMass unpackCoefficients raw / Fintype.card SecretKey := by
  have layouts : (univ.image unpackCoefficients).Nonempty :=
    ⟨unpackCoefficients raw, mem_image_of_mem unpackCoefficients (mem_univ raw)⟩
  have fiber : (univ.filter fun z => unpackCoefficients z = unpackCoefficients raw).Nonempty :=
    ⟨raw, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hl : ((univ.image unpackCoefficients).card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr layouts).ne'
  have hf : ((univ.filter fun z => unpackCoefficients z = unpackCoefficients raw).card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr fiber).ne'
  have hs : (Fintype.card SecretKey : ℚ) ≠ 0 := by positivity
  unfold _root_.Uniform2752.Reader.Prep.Root.prior _root_.Uniform2752.Reader.Prep.Root.layouts _root_.Uniform2752.Reader.Prep.Root.fibre rawMass
  field_simp [hl, hf, hs] <;> ring

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b : (seededTags a Q input).B)

theorem seeded_tag_mass :
    let key := tagData a Q input b
    (seededTags a Q input).w b = seedTagMass a Q input key.raw key.target key.sk key.fiber key.coin := by
  let key := tagData a Q input b
  change (_root_.Uniform2752.Reader.Prep.Root.prior unpackCoefficients (key.raw, key.sk) * 1 *
    (1 / (Fintype.card (Tables (domain a Q)) : ℚ))) *
    (((coinSample a).law.wt key.coin * sfWeight (targetDecoder a Q input key.raw key.target) key.fiber) *
      (Fintype.card SeedWords : ℚ)⁻¹) = _
  rw [prior_eq]
  unfold seedTagMass
  ring

theorem installed_row_event (r : Starts) (obs : DigTab) (e : SeededRows a Q input) :
    let key := tagData a Q input b
    (rowFresh a Q input e = true ∧ proposal a Q input e = some b ∧ obsHead a Q input e = (r, obs)) ↔
      rowEvent a Q input (seededTags a Q input) key.raw key.target key.sk key.fiber key.coin key.seed r obs e := by
  let key := tagData a Q input b
  have same (h : e.2.1.1 = key.raw) :
      (decoded a Q input).dec key.raw e.2.2.1 e.2.2.2.2 = rowValue a Q input e := by
    unfold rowValue
    rw [h]
  constructor
  · rintro ⟨_, tagged, observed⟩
    have tag := (proposal_eq_some_iff a Q input e b).mp tagged
    have heads := (obsHead_eq_iff a Q input e b tag r obs).mp observed
    obtain ⟨raw, sk, table, coin, fiber, seed⟩ := tag
    change e.2.1.1 = key.raw at raw
    unfold rowEvent
    dsimp only
    rw [same raw]
    exact ⟨raw, coin, ⟨sk, fiber, heads.1, table, heads.2⟩, seed⟩
  · intro event
    obtain ⟨raw, coin, payload⟩ := event
    change e.2.1.1 = key.raw at raw
    dsimp only at payload
    rw [same raw] at payload
    obtain ⟨⟨sk, fiber, starts, table, digest⟩, seed⟩ := payload
    have tag : TagEvent a Q input e b := ⟨raw, sk, table, coin, fiber, seed⟩
    exact ⟨rowFresh_of_table a Q input e b table, (proposal_eq_some_iff a Q input e b).mpr tag,
      (obsHead_eq_iff a Q input e b tag r obs).mpr ⟨starts, digest⟩⟩

theorem seeded_active_count
    (z : Option (seededTags a Q input).B → Slot (Q - 2))
    (align : (z (some b)).input = quietScan (normalizedCarry a Q (tagData a Q input b).raw (tagData a Q input b).target))
    (r : Starts) (obs : DigTab) :
    let tg := tg a Q input (seededSelector a Q input)
    castQ ((((univ.filter fun e : SeededRows a Q input =>
      rowFresh a Q input e = true ∧ proposal a Q input e = some b ∧ obsHead a Q input e = (r, obs)).card : ℚ) /
      (Fintype.card (SeededRows a Q input) : ℚ))) =
      castQ (tg.T.w b) *
        Pr[= r | tab (fun _ : Message => (config (gameAt (F a Q input) tg.T Q z tg.hu b)).r0Dist)] *
        Pr[= obs | tab (fun _ : Salt × Message => optionsAt (F a Q input) tg.T Q z b)] := by
  let tg := tg a Q input (seededSelector a Q input)
  let key := tagData a Q input b
  let L := (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).2.2
  have copiesPos : (0 : ℚ) < copies L.p b.1.val := by
    rw [copies_cast _ L.p_nn]
    exact mul_pos (forwardLeaves_pos (domain a Q) (bank a Q) (C a Q input) b.1.val)
      (Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (L.p i).den_pos))
  letI : Nonempty (Tickets tg.T.p) := ⟨⟨b.1.val, ⟨0, by exact_mod_cast copiesPos⟩⟩⟩
  exact row_event_probability_of_slot a Q input tg.T key.raw key.target key.sk key.fiber key.coin key.seed
    r obs (F a Q input) z b tg.hu (tagData_live a Q input b) (seeded_tag_mass a Q input b) align
    rfl _ (installed_row_event a Q input b r obs)

#print axioms seeded_tag_mass
#print axioms installed_row_event
#print axioms seeded_active_count
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
