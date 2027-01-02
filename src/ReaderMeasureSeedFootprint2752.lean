import Uniform2752NonceInstalledPosterior
import ReaderMeasureFoot2752

/-! Stable retained cells for one sampled posterior seed. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2754.Images (RawTable)
open Alias29.Contest (extend)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.FocusedOwner (E)
open Uniform2752.Reader.FocusedFoot (focusedFoot focusedFoot_same focused_replace
  extra_scan_fixed queryList_and_eval_eq)
open Uniform2752.Reader.Prep.Measure (Policy)
open Uniform2752.Reader.PM (quarter_book)
open Uniform2752.Reader.QuarterShift (cellSwap deepZeros)
open Uniform2752.Reader.Program (queryList)
open Uniform2752.Reader.PlaceLayers (layerLeaves)
open Uniform2752.Reuse.Mask.LogRows (Replacement)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (form packet U labels_eq)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (mixed keptScan)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {D : Finset Query}

private def maskedHash (h : Tables D) : Hash :=
  extend D ∅ (Uniform2752.Reader.PM.mask h)

private def cleanedHash (h : Tables D) : Hash :=
  extend D ∅ (cleanTab h)

private theorem maskedHash_agrees {h g : Tables D} (q : Query)
    (same : ∀ d : ↥D, d.val = q → h d = g d) : maskedHash h q = maskedHash g q := by
  by_cases inside : q ∈ D
  · have eq := same ⟨q,inside⟩ rfl
    simp [maskedHash, extend, inside, Uniform2752.Reader.PM.mask, eq]
  · simp [maskedHash, extend, inside]

private theorem cleanedHash_agrees {h g : Tables D} (q : Query)
    (same : ∀ d : ↥D, d.val = q → h d = g d) : cleanedHash h q = cleanedHash g q := by
  by_cases inside : q ∈ D
  · have eq := same ⟨q,inside⟩ rfl
    simp [cleanedHash, extend, inside, cleanTab, Uniform2752.Reader.PM.mask, eq]
  · simp [cleanedHash, extend, inside]

private def deepFoot (seed : SeedWords) (h : Tables D) (d : ↥D) : Prop :=
  ∃ l, form l ≠ .out ∧ form l ≠ .seed ∧ packet (U seed (maskedHash h)) l = d.val

private theorem deepFoot_of_agree {seed : SeedWords} {h g : Tables D}
    (same : ∀ d, deepFoot seed h d → h d = g d) :
    deepFoot seed h = deepFoot seed g ∧ deepZeros D seed h = deepZeros D seed g := by
  have labels : U seed (maskedHash h) = U seed (maskedHash g) := by
    apply labels_eq
    intro l out nonseed
    apply maskedHash_agrees
    intro d hd
    exact same d ⟨l,out,nonseed,hd.symm⟩
  constructor
  · unfold deepFoot
    rw [labels]
  · funext p i
    unfold deepZeros
    rw [show U seed (extend D ∅ (Uniform2752.Reader.PM.mask h)) =
      U seed (extend D ∅ (Uniform2752.Reader.PM.mask g)) from labels]

private def cleanTopFoot (raw : RawTable) (h : Tables D) (d : ↥D) : Prop :=
  d.val ∈ queryList (mixed raw (cleanedHash h)) (layerLeaves 0 3 0) ∨
    keptScan raw (cleanedHash h) d.val

private theorem cleanTopFoot_of_agree (raw : RawTable) {h g : Tables D}
    (same : ∀ d, cleanTopFoot raw h d → h d = g d) :
    cleanTopFoot raw h = cleanTopFoot raw g ∧ carryOfTop raw h = carryOfTop raw g := by
  have leaves : ∀ q ∈ queryList (mixed raw (cleanedHash h)) (layerLeaves 0 3 0),
      mixed raw (cleanedHash h) q = mixed raw (cleanedHash g) q := by
    intro q asked
    by_cases classified : (Uniform2752.Reader.PlaceLayers.cls q).isSome
    · simp only [mixed, Uniform2752.Reader.PM.UpperWalk.mix, if_pos classified]
      apply cleanedHash_agrees
      intro d hd
      exact same d (.inl (hd.symm ▸ asked))
    · simp only [mixed, Uniform2752.Reader.PM.UpperWalk.mix, if_neg classified]
  have keeps : ∀ q, keptScan raw (cleanedHash h) q → cleanedHash h q = cleanedHash g q := by
    intro q asked
    apply cleanedHash_agrees
    intro d hd
    exact same d (.inr (hd.symm ▸ asked))
  have trace := (queryList_and_eval_eq (layerLeaves 0 3 0) _ _ leaves).1
  have scan := (extra_scan_fixed leaves keeps).2
  constructor
  · unfold cleanTopFoot
    rw [trace, scan]
  · exact carry_on_queries raw h g leaves keeps

variable (a : Adversary signSub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

private def guardedPaid (extra : ↥(domain a Q) → Prop) : Policy (domain a Q) :=
  (⟨bank a Q, paidBase (bank a Q) input, _root_.Uniform2752.Reader.Prep.Measure.Owner.zeroExit, focusedEntry input, extra⟩ :
    Policy (domain a Q)).guard

/-- The ordinary and shifted paid reads, with the address, top and
message support required to compare one sampled posterior seed. -/
def seedFoot (raw : RawTable) (seed : SeedWords) (extra : ↥(domain a Q) → Prop)
    (h : Tables (domain a Q)) (d : ↥(domain a Q)) : Prop :=
  let p := guardedPaid a Q input extra
  focusedFoot p E h d ∨ deepFoot seed h d ∨
    (∃ q, focusedFoot p E (shift a Q seed h) q ∧
      cellSwap (quarter_book (bank a Q)) (deepZeros (domain a Q) seed h) q = d) ∨
    cleanTopFoot raw h d ∨ d.val ∈ msgCoordinates

theorem seedFoot_data (raw : RawTable) (seed : SeedWords) (extra : ↥(domain a Q) → Prop)
    {h g : Tables (domain a Q)}
    (same : ∀ d, seedFoot a Q input raw seed extra h d → h d = g d) :
    Replacement (bank a Q) (paidBase (bank a Q) input) h g ∧
    seedFoot a Q input raw seed extra h = seedFoot a Q input raw seed extra g ∧
    Replacement (bank a Q) (paidBase (bank a Q) input) (shift a Q seed h) (shift a Q seed g) ∧
    rowDecisions a Q input h seed = rowDecisions a Q input g seed ∧
    carryOfTop raw h = carryOfTop raw g ∧ observedWords a Q h = observedWords a Q g := by
  let p := guardedPaid a Q input extra
  have ordinary (d : ↥(domain a Q)) (hd : focusedFoot p E h d) := same d (.inl hd)
  have ordinaryStable := focusedFoot_same p E h g ordinary
  obtain ⟨deepStable, zeros⟩ := deepFoot_of_agree (seed := seed) (h := h) (g := g)
    (fun d hd => same d (.inr (.inl hd)))
  obtain ⟨topStable, carry⟩ := cleanTopFoot_of_agree raw (h := h) (g := g)
    (fun d hd => same d (.inr (.inr (.inr (.inl hd)))))
  have shifted (q : ↥(domain a Q)) (hq : focusedFoot p E (shift a Q seed h) q) :
      shift a Q seed h q = shift a Q seed g q := by
    change h (cellSwap (quarter_book (bank a Q)) (deepZeros (domain a Q) seed h) q) =
      g (cellSwap (quarter_book (bank a Q)) (deepZeros (domain a Q) seed g) q)
    rw [← zeros]
    exact same _ (.inr (.inr (.inl ⟨q,hq,rfl⟩)))
  have shiftedStable := focusedFoot_same p E _ _ shifted
  have shiftMask : Replacement (bank a Q) (paidBase (bank a Q) input)
      (shift a Q seed h) (shift a Q seed g) :=
    focused_replace p E _ _ shifted
  have words : observedWords a Q h = observedWords a Q g := by
    funext rm
    let d : ↥(domain a Q) := ⟨msg rm.1 rm.2, messages a Q rm.1 rm.2⟩
    change h d = g d
    exact same d (.inr (.inr (.inr (.inr (Finset.mem_image.mpr ⟨rm, Finset.mem_univ _, rfl⟩)))))
  refine ⟨focused_replace p E h g ordinary, ?_, shiftMask, shiftMask.mask_eq, carry, words⟩
  · unfold seedFoot
    change (fun d => focusedFoot p E h d ∨ deepFoot seed h d ∨
      (∃ q, focusedFoot p E (shift a Q seed h) q ∧
        cellSwap (quarter_book (bank a Q)) (deepZeros (domain a Q) seed h) q = d) ∨
      cleanTopFoot raw h d ∨ d.val ∈ msgCoordinates) =
      (fun d => focusedFoot p E g d ∨ deepFoot seed g d ∨
        (∃ q, focusedFoot p E (shift a Q seed g) q ∧
          cellSwap (quarter_book (bank a Q)) (deepZeros (domain a Q) seed g) q = d) ∨
        cleanTopFoot raw g d ∨ d.val ∈ msgCoordinates)
    rw [ordinaryStable, deepStable, shiftedStable, zeros, topStable]

theorem seedFoot_observations (raw : RawTable) (seed : SeedWords) (extra : ↥(domain a Q) → Prop)
    {h g : Tables (domain a Q)}
    (same : ∀ d, seedFoot a Q input raw seed extra h d → h d = g d) :
    rowDecisions a Q input h seed = rowDecisions a Q input g seed ∧
    carryOfTop raw h = carryOfTop raw g ∧ observedWords a Q h = observedWords a Q g :=
  (seedFoot_data a Q input raw seed extra same).2.2.2

theorem seedFoot_laws (raw : RawTable) (seed : SeedWords) (extra : ↥(domain a Q) → Prop)
    {h g : Tables (domain a Q)}
    (same : ∀ d, seedFoot a Q input raw seed extra h d → h d = g d) :
    Replacement (bank a Q) (paidBase (bank a Q) input) h g ∧
    seedFoot a Q input raw seed extra h = seedFoot a Q input raw seed extra g ∧
    ∀ x : Payload, x.1 = seed → kernel a Q input raw h x = kernel a Q input raw g x := by
  obtain ⟨paid, retained, _, decisions, carry, words⟩ := seedFoot_data a Q input raw seed extra same
  refine ⟨paid, retained, fun x hx => kernel_congr a Q input raw x ?_ carry words⟩
  simpa only [hx] using decisions

/-- Freeze the paid and posterior observations needed at this seed. -/
def seedFreeze (raw : RawTable) (seed : SeedWords) (extra : ↥(domain a Q) → Prop)
    (h : Tables (domain a Q)) (d : ↥(domain a Q)) : Option (BitVec 256) :=
  if seedFoot a Q input raw seed extra h d then some (h d) else none

theorem seedFreeze_eq (raw : RawTable) (seed : SeedWords) (extra : ↥(domain a Q) → Prop)
    {h g : Tables (domain a Q)}
    (same : ∀ d, seedFoot a Q input raw seed extra h d → h d = g d) :
    seedFreeze a Q input raw seed extra h = seedFreeze a Q input raw seed extra g := by
  have stable := (seedFoot_laws a Q input raw seed extra same).2.1
  funext d
  unfold seedFreeze
  rw [← stable]
  by_cases kept : seedFoot a Q input raw seed extra h d
  · rw [if_pos kept, if_pos kept, same d kept]
  · rw [if_neg kept, if_neg kept]

#print axioms seedFoot_observations
#print axioms seedFoot_laws
#print axioms seedFreeze_eq

end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
