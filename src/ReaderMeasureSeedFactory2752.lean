import ReaderMeasureSeedFootprint2752
import ReaderMeasureSnapshotPosterior2752
import ReaderMeasureMatch2752
import ReaderMeasurePlaced2752

/-! A placed measured book with retention at the sampled posterior seed. -/
namespace Uniform2752.Reader.Prep.Measure

open ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.Images.Tree (seed128)
open Alias29.U2752 (legacy2752 SignerLog)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open Alias29.U2754.Images (Address Bank RawTable gather gather_bij scatter select)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.FocusedOwner (E)
open Uniform2752.Reader.FocusedFoot (focusedFoot focusedFoot_same focused_replace)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (Payload kernel seedFoot seedFoot_laws)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000

structure SeedFactory (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign) (coin : Draw) (V : Type) where
  seed : coin.I → SeedWords
  extra : coin.I → ↥(domain a Q) → Prop
  service : Snapshot (domain a Q) coin → ServiceRecord (domain a Q) V

namespace SeedFactory
variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
    {input : Input legacy2752.sizes .sign} {coin : Draw} {V : Type}
    (f : SeedFactory a Q input coin V)

abbrev normalize (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (raw : RawTable) (x : Tables (domain a Q)) : Tables (domain a Q) :=
  Alias29.U2754.Images.install (seed128 0) (domain a Q) (Snapshot.cover (bank a Q) 0) raw x

private theorem normalize_at (raw : RawTable) (x y : Tables (domain a Q)) (d : ↥(domain a Q))
    (same : (∀ b : Address, Alias29.U2754.Images.request (seed128 0) b ≠ d.val) → x d = y d) :
    normalize a Q raw x d = normalize a Q raw y d := by
  classical
  by_cases on : ∃ b : Address, Alias29.U2754.Images.request (seed128 0) b = d.val
  · obtain ⟨b, eq⟩ := on
    let inc := select (seed128 0) (domain a Q) (Snapshot.cover (bank a Q) 0)
    have hd : inc b = d := Subtype.ext eq
    have read (z : Tables (domain a Q)) : normalize a Q raw z ∘ inc = scatter raw := by
      apply gather_bij.1
      exact (Alias29.U2754.Images.read_installed (seed128 0) (domain a Q)
        (Snapshot.cover (bank a Q) 0) raw z).trans
        ((Equiv.ofBijective gather gather_bij).apply_symm_apply raw).symm
    rw [← hd]
    exact (congrFun (read x) b).trans (congrFun (read y) b).symm
  · have off : ∀ b : Address, Alias29.U2754.Images.request (seed128 0) b ≠ d.val :=
      fun b eq => on ⟨b,eq⟩
    rw [Alias29.U2754.Images.untouched _ _ _ raw x d off,
      Alias29.U2754.Images.untouched _ _ _ raw y d off]
    exact same off

private def paidPolicy (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign) : Policy (domain a Q) :=
  ⟨bank a Q, paidBase (bank a Q) input, Owner.zeroExit, focusedEntry input, fun _ => False⟩

private def guardedPolicy (c : coin.I) : Policy (domain a Q) :=
  ({ paidPolicy a Q input with extra := f.extra c }).guard

/-- The original paid test and the posterior test at the installed
reference have different inputs, and retain their respective reads. -/
def retained (raw : RawTable) (c : coin.I) (x : Tables (domain a Q)) (d : ↥(domain a Q)) : Prop :=
  focusedFoot (f.guardedPolicy c) E x d ∨
    seedFoot a Q input raw (f.seed c) (f.extra c) (normalize a Q raw x) d

def record (i : (base (domain a Q) coin).I) : Snapshot (domain a Q) coin :=
  ⟨i.1.1, i.2.1, fun d =>
    if f.retained i.1.1 i.2.1 i.2.2 d then some (normalize a Q i.1.1 i.2.2 d) else none⟩

theorem record_eq (i : (base (domain a Q) coin).I) (y : Tables (domain a Q))
    (same : ∀ d, f.retained i.1.1 i.2.1 i.2.2 d → i.2.2 d = y d) :
    f.record i = f.record ⟨i.1, i.2.1, y⟩ := by
  let raw := i.1.1
  let c := i.2.1
  let x := i.2.2
  have ordinary := focusedFoot_same (f.guardedPolicy c) E x y
    (fun d hd => same d (.inl hd))
  have normSame (d : ↥(domain a Q)) (hd : seedFoot a Q input raw (f.seed c) (f.extra c) (normalize a Q raw x) d) :
      normalize a Q raw x d = normalize a Q raw y d :=
    normalize_at (a := a) (Q := Q) raw x y d (fun _ => same d (.inr hd))
  have shifted := (seedFoot_laws a Q input raw (f.seed c) (f.extra c) normSame).2.1
  have stable : f.retained raw c x = f.retained raw c y := by
    unfold retained
    rw [ordinary, shifted]
  change Snapshot.mk raw c _ = Snapshot.mk raw c _
  apply congrArg (Snapshot.mk raw c)
  funext d
  change (if f.retained raw c x d then some (normalize a Q raw x d) else none) =
    (if f.retained raw c y d then some (normalize a Q raw y d) else none)
  rw [← stable]
  by_cases keep : f.retained raw c x d
  · rw [if_pos keep, if_pos keep, normalize_at (a := a) (Q := Q) raw x y d (fun _ => same d keep)]
  · rw [if_neg keep, if_neg keep]

theorem reference_agrees (i : (base (domain a Q) coin).I) (d : ↥(domain a Q))
    (keep : f.retained i.1.1 i.2.1 i.2.2 d) :
    (f.record i).reference (bank a Q) d.val = normalize a Q i.1.1 i.2.2 d := by
  unfold Snapshot.reference Snapshot.installed Proposal.input
  simp only [Alias29.U2752.Coupled.fillFree, dif_pos d.property]
  apply normalize_at (a := a) (Q := Q)
  intro off
  change ((if f.retained i.1.1 i.2.1 i.2.2 d then
    some (normalize a Q i.1.1 i.2.2 d) else none).getD 0) = i.2.2 d
  rw [if_pos keep]
  exact Alias29.U2754.Images.untouched _ _ _ i.1.1 i.2.2 d off

theorem reference_kernel (i : (base (domain a Q) coin).I) (x : Payload)
    (seed : x.1 = f.seed i.2.1) :
    kernel a Q input i.1.1 (normalize a Q i.1.1 i.2.2) x =
      kernel a Q input i.1.1 (fun d => (f.record i).reference (bank a Q) d.val) x := by
  have same : ∀ d, seedFoot a Q input i.1.1 (f.seed i.2.1) (f.extra i.2.1)
      (normalize a Q i.1.1 i.2.2) d →
      normalize a Q i.1.1 i.2.2 d = (f.record i).reference (bank a Q) d.val :=
    fun d keep => (f.reference_agrees i d (.inr keep)).symm
  exact (seedFoot_laws a Q input i.1.1 (f.seed i.2.1) (f.extra i.2.1) same).2.2 x seed

private def core : Factory (domain a Q) coin V := ⟨paidPolicy a Q input, f.service⟩

def direct : Direct (domain a Q) coin (↥(domain a Q)) V := f.core.directWith f.record

theorem protects (i : f.direct.Index) (d : ↥(domain a Q))
    (keep : f.retained i.1.1.1 i.1.2.1 i.1.2.2 d) :
    f.core.sendWith f.record i d = none := by
  have held : (f.record i.1).retained d = some (normalize a Q i.1.1.1 i.1.2.2 d) :=
    if_pos keep
  simp [Factory.sendWith, Factory.forward, held]

def placement : Direct.Placement f.direct :=
  f.core.placementWith f.record (fun i y same =>
    (f.record_eq i.1 y (fun d keep => (same d (f.protects i d keep)).symm)).symm)

theorem paidRows (n : ℕ) :
    LocalRows (bank a Q) (paidBase (bank a Q) input) coin (fullTree (domain a Q) coin)
      f.direct.pad.book n f.placement.routes.copies := by
  intro b
  let i := f.direct.drop b.1
  exact focused_replace (f.guardedPolicy i.1.2.1) E b.1.1.2.2
    ((f.placement.routes.projection n).key b).2.2
    (fun d keep => (f.placement.routes.untouched n b d (f.protects i d (.inl keep))).symm)

#print axioms record_eq
#print axioms reference_kernel
#print axioms paidRows

end SeedFactory
end
end Uniform2752.Reader.Prep.Measure
