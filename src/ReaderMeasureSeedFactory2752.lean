import ReaderMeasureSeedFootprint2752
import ReaderMeasureSnapshotPosterior2752
import ReaderMeasureAccept2752
import ReaderMeasurePlaced2752
import SignLogInstalledGridCapacity2752

/-! A placed measured book with retention at the sampled posterior seed. -/
namespace Uniform2752.Reader.Prep.Measure

open ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.Images.Tree (seed128)
open Alias29.U2752 (legacy2752)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open Alias29.U2754.Images (Address RawTable gather gather_bij scatter select)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.PlaceLayers (allSched cls total)
open Uniform2752.Reader.FocusedOwner (E)
open Uniform2752.Reader.FocusedFoot (focusedFoot focusedFoot_same focused_replace)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior
  (Payload kernel seedFoot seedFoot_laws seedFoot_observations rowDecisions carryOfTop observedWords)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (overlay)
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

structure SeedFactory (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign) (coin : Draw) (V : Type) where
  seed : coin.I → SeedWords
  extra : coin.I → ↥(domain a Q) → Prop
  service : Snapshot (domain a Q) coin → ServiceRecord (domain a Q) V

/-- Complete the original retained table before installing the raw bank. -/
def Snapshot.posteriorOrdinary {D : Finset Query} {coin : Draw} (u : Snapshot D coin) : Tables D :=
  fun d => (u.retained d).getD 0

namespace SeedFactory
variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
    {input : Input legacy2752.sizes .sign} {coin : Draw} {V : Type}
    (f : SeedFactory a Q input coin V)

abbrev normalize (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (raw : RawTable) (x : Tables (domain a Q)) : Tables (domain a Q) :=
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

private def paidPolicy (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign) : Policy (domain a Q) :=
  ⟨bank a Q, paidBase (bank a Q) input, Owner.zeroExit, focusedEntry input, fun _ => False⟩

private def guardedPolicy (c : coin.I) : Policy (domain a Q) :=
  ({ paidPolicy a Q input with extra := f.extra c }).guard

/-- Retain the paid test and the posterior reads from both table views. -/
def retained (raw : RawTable) (c : coin.I) (x : Tables (domain a Q)) (d : ↥(domain a Q)) : Prop :=
  focusedFoot (f.guardedPolicy c) E x d ∨
    seedFoot a Q input raw (f.seed c) (f.extra c) x d ∨
    seedFoot a Q input raw (f.seed c) (f.extra c) (normalize a Q raw x) d

def record (i : (base (domain a Q) coin).I) : Snapshot (domain a Q) coin :=
  ⟨i.1.1, i.2.1, fun d =>
    if f.retained i.1.1 i.2.1 i.2.2 d then some (i.2.2 d) else none⟩

theorem record_eq (i : (base (domain a Q) coin).I) (y : Tables (domain a Q))
    (same : ∀ d, f.retained i.1.1 i.2.1 i.2.2 d → i.2.2 d = y d) :
    f.record i = f.record ⟨i.1, i.2.1, y⟩ := by
  let raw := i.1.1
  let c := i.2.1
  let x := i.2.2
  have ordinary := focusedFoot_same (f.guardedPolicy c) E x y
    (fun d hd => same d (.inl hd))
  have original := (seedFoot_laws a Q input raw (f.seed c) (f.extra c)
    (h := x) (g := y) (fun d hd => same d (.inr (.inl hd)))).2.1
  have normSame (d : ↥(domain a Q)) (hd : seedFoot a Q input raw (f.seed c) (f.extra c) (normalize a Q raw x) d) :
      normalize a Q raw x d = normalize a Q raw y d :=
    normalize_at (a := a) (Q := Q) raw x y d (fun _ => same d (.inr (.inr hd)))
  have shifted := (seedFoot_laws a Q input raw (f.seed c) (f.extra c) normSame).2.1
  have stable : f.retained raw c x = f.retained raw c y := by
    unfold retained
    rw [ordinary, original, shifted]
  change Snapshot.mk raw c _ = Snapshot.mk raw c _
  apply congrArg (Snapshot.mk raw c)
  funext d
  change (if f.retained raw c x d then some (x d) else none) =
    (if f.retained raw c y d then some (y d) else none)
  rw [← stable]
  by_cases keep : f.retained raw c x d
  · rw [if_pos keep, if_pos keep, same d keep]
  · rw [if_neg keep, if_neg keep]

theorem ordinary_agrees (i : (base (domain a Q) coin).I) (d : ↥(domain a Q))
    (keep : f.retained i.1.1 i.2.1 i.2.2 d) :
    (f.record i).posteriorOrdinary d = i.2.2 d := by
  change ((if f.retained i.1.1 i.2.1 i.2.2 d then some (i.2.2 d) else none).getD 0) = _
  exact congrArg (fun v : Option Ans => v.getD 0) (if_pos keep)

theorem reference_agrees (i : (base (domain a Q) coin).I) (d : ↥(domain a Q))
    (keep : f.retained i.1.1 i.2.1 i.2.2 d) :
    (f.record i).reference (bank a Q) d.val = normalize a Q i.1.1 i.2.2 d := by
  unfold Snapshot.reference Snapshot.installed Proposal.input
  simp only [Alias29.U2752.Coupled.fillFree, dif_pos d.property]
  exact normalize_at (a := a) (Q := Q) i.1.1 (f.record i).posteriorOrdinary i.2.2 d
    (fun _ => f.ordinary_agrees i d keep)

theorem ordinary_kernel (i : (base (domain a Q) coin).I) (x : Payload)
    (seed : x.1 = f.seed i.2.1) :
    kernel a Q input i.1.1 i.2.2 x = kernel a Q input i.1.1 (f.record i).posteriorOrdinary x := by
  have same : ∀ d, seedFoot a Q input i.1.1 (f.seed i.2.1) (f.extra i.2.1) i.2.2 d →
      i.2.2 d = (f.record i).posteriorOrdinary d :=
    fun d keep => (f.ordinary_agrees i d (.inr (.inl keep))).symm
  exact (seedFoot_laws a Q input i.1.1 (f.seed i.2.1) (f.extra i.2.1) same).2.2 x seed

theorem reference_kernel (i : (base (domain a Q) coin).I) (x : Payload)
    (seed : x.1 = f.seed i.2.1) :
    kernel a Q input i.1.1 (normalize a Q i.1.1 i.2.2) x =
      kernel a Q input i.1.1 (fun d => (f.record i).reference (bank a Q) d.val) x := by
  have same : ∀ d, seedFoot a Q input i.1.1 (f.seed i.2.1) (f.extra i.2.1)
      (normalize a Q i.1.1 i.2.2) d →
      normalize a Q i.1.1 i.2.2 d = (f.record i).reference (bank a Q) d.val :=
    fun d keep => (f.reference_agrees i d (.inr (.inr keep))).symm
  exact (seedFoot_laws a Q input i.1.1 (f.seed i.2.1) (f.extra i.2.1) same).2.2 x seed

private def core : Factory (domain a Q) coin V := ⟨paidPolicy a Q input, f.service⟩

def direct : Direct (domain a Q) coin (↥(domain a Q)) V := f.core.directWith f.record

theorem protects (i : f.direct.Index) (d : ↥(domain a Q))
    (keep : f.retained i.1.1.1 i.1.2.1 i.1.2.2 d) :
    f.core.sendWith f.record i d = none := by
  have held : (f.record i.1).retained d = some (i.1.2.2 d) :=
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

/-- The ordinary source table after the measured pairing writes physical values. -/
def writtenOrdinary (i : f.direct.pad.Index) (v : Query → Ans) : Tables (domain a Q) :=
  (f.placement.routes.put i v).1.2.2

theorem written_observations (i : f.direct.pad.Index) (v : Query → Ans) :
    rowDecisions a Q input (f.writtenOrdinary i v) (f.seed i.1.2.1) =
      rowDecisions a Q input i.1.2.2 (f.seed i.1.2.1) ∧
    carryOfTop i.1.1.1 (f.writtenOrdinary i v) = carryOfTop i.1.1.1 i.1.2.2 ∧
    observedWords a Q (f.writtenOrdinary i v) = observedWords a Q i.1.2.2 := by
  have agree : ∀ d, seedFoot a Q input i.1.1.1 (f.seed i.1.2.1) (f.extra i.1.2.1) i.1.2.2 d →
      i.1.2.2 d = f.writtenOrdinary i v d := by
    intro d keep
    have no : (f.placement.routes.link i).send (.inl d) = none :=
      f.protects (f.direct.drop i) d (.inr (.inl keep))
    exact ((f.placement.routes.link i).untouched (f.direct.pad.words i) v no).symm
  obtain ⟨decisions, carry, words⟩ :=
    seedFoot_observations a Q input i.1.1.1 (f.seed i.1.2.1) (f.extra i.1.2.1) agree
  exact ⟨decisions.symm, carry.symm, words.symm⟩

/-- The source coordinates changed by the actual ordinary part of the pairing. -/
def ordinaryMask (i : f.direct.pad.Index) (d : ↥(domain a Q)) : Prop :=
  ∃ q, (f.placement.routes.link i).send (.inl d) = some q

def overlayWrite (i : f.direct.pad.Index) (z : Tables (domain a Q)) (fallback : Query → Ans) :
    Query → Ans := fun q =>
  match (f.placement.routes.link i).slot q with
  | some (.inl d) => z d
  | _ => fallback q

theorem written_overlay (i : f.direct.pad.Index) (z : Tables (domain a Q)) (fallback : Query → Ans) :
    f.writtenOrdinary i (f.overlayWrite i z fallback) = overlay (f.ordinaryMask i) i.1.2.2 z := by
  funext d
  let p := f.placement.routes.link i
  have basis : f.writtenOrdinary i (f.overlayWrite i z fallback) d =
      p.write (f.direct.pad.words i) (f.overlayWrite i z fallback) (.inl d) := rfl
  rw [basis]
  unfold overlay
  cases send : p.send (.inl d) with
  | none =>
    have no : ¬ f.ordinaryMask i d := by
      rintro ⟨q, same⟩
      change p.send (.inl d) = some q at same
      rw [send] at same
      cases same
    rw [if_neg no]
    exact p.untouched _ _ send
  | some q =>
    have yes : f.ordinaryMask i d := ⟨q, send⟩
    have slot := (p.inverse (.inl d) q).mp send
    rw [if_pos yes, p.hit _ _ send]
    change (match p.slot q with | some (.inl e) => z e | _ => fallback q) = z d
    rw [slot]

theorem overlay_observations (i : f.direct.pad.Index) (z : Tables (domain a Q)) :
    let y := overlay (f.ordinaryMask i) i.1.2.2 z
    rowDecisions a Q input y (f.seed i.1.2.1) = rowDecisions a Q input i.1.2.2 (f.seed i.1.2.1) ∧
    carryOfTop i.1.1.1 y = carryOfTop i.1.1.1 i.1.2.2 ∧
    observedWords a Q y = observedWords a Q i.1.2.2 := by
  have ok := f.written_observations i (f.overlayWrite i z (fun _ => 0))
  rw [f.written_overlay i z (fun _ => 0)] at ok
  exact ok

theorem old_word (i : f.direct.pad.Index) (d : ↥(domain a Q)) (q : Query)
    (send : f.placement.send (f.direct.drop i) d = some q) :
    f.placement.routes.old i q = i.1.2.2 d := by
  have linkSend : (f.placement.routes.link i).send (.inl d) = some q := send
  have slot := ((f.placement.routes.link i).inverse (.inl d) q).mp linkSend
  simp only [Direct.Routes.old, Pairing.read, slot, Option.map_some, Option.getD_some] <;> rfl

theorem chain_send (i : f.direct.Index) (d : ↥(domain a Q))
    (k : ℕ) (hk : k < total) (hq : cls d.val = some k)
    (unused : ¬ f.retained i.1.1.1 i.1.2.1 i.1.2.2 d)
    (align : (f.service (f.record i.1)).rebase ((f.record i.1).moved (bank a Q) d) =
      (f.record i.1).moved (bank a Q) d) :
    f.placement.send i d = some ((f.record i.1).moved (bank a Q) d).val := by
  have ne : d.val ≠ (allSched 0).d0 k :=
    fun eq => unused (.inl (.inl (.inr ⟨k, hk, eq.symm⟩)))
  exact (f.core.sent (f.record i.1) i.2.1 d _).mpr
    ⟨if_neg unused, (f.core.chain_domain (f.record i.1) i.2.1 d k hk hq).mpr ne,
      congrArg Subtype.val align⟩

theorem chain_old_word (i : f.direct.pad.Index) (d : ↥(domain a Q))
    (k : ℕ) (hk : k < total) (hq : cls d.val = some k)
    (unused : ¬ f.retained i.1.1.1 i.1.2.1 i.1.2.2 d)
    (align : (f.service (f.record i.1)).rebase ((f.record i.1).moved (bank a Q) d) =
      (f.record i.1).moved (bank a Q) d) :
    f.placement.routes.old i ((f.record i.1).moved (bank a Q) d).val = i.1.2.2 d :=
  f.old_word i d _ (f.chain_send (f.direct.drop i) d k hk hq unused align)

theorem retained_old_spare (i : f.direct.pad.Index) (d : ↥(domain a Q))
    (keep : f.retained i.1.1.1 i.1.2.1 i.1.2.2 d) (q : ↥f.direct.pool)
    (free : q.val ∈ f.direct.book.space.cells (f.direct.drop i))
    (address : ((f.service (f.record i.1)).rebase ((f.record i.1).moved (bank a Q) d)).val = q.val) :
    f.placement.routes.old i q.val = i.2.2 (.inr q) := by
  let j := f.direct.drop i
  have no : ¬ ∃ e, f.placement.send j e = some q.val := by
    rintro ⟨e, sent⟩
    have eQ := ((f.core.sent (f.record i.1) j.2.1 e q.val).mp sent).2.2
    have ed := (f.core.address (f.record i.1)).injective (Subtype.ext (eQ.trans address.symm))
    subst e
    exact Option.noConfusion (sent.symm.trans (f.protects j d keep))
  have sent : (f.placement.routes.link i).send (.inr (.inr q)) = some q.val :=
    (Pairing.spare_iff (J := ↥(domain a Q)) f.direct.pool
      (f.direct.book.space.cells j) (f.placement.send j) q q.val).mpr ⟨⟨free, no⟩, rfl⟩
  have slot := ((f.placement.routes.link i).inverse (.inr (.inr q)) q.val).mp sent
  simp only [Direct.Routes.old, Pairing.read, slot, Option.map_some, Option.getD_some] <;> rfl

#print axioms record_eq
#print axioms ordinary_kernel
#print axioms reference_kernel
#print axioms paidRows
#print axioms written_observations
#print axioms overlay_observations
#print axioms chain_old_word
#print axioms retained_old_spare

end SeedFactory
end
end Uniform2752.Reader.Prep.Measure

namespace Uniform2752.Reader.Prep.Measure.SeedSaltBook

open ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.U2752 (legacy2752)
open Alias29.U2754.Images (RawTable)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Bid Entry Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2752.Reader.ConcreteKernel
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (decoded flat Payload)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords SaltWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

abbrev Rank := Fin ((decoded a Q input).N / (Fintype.card SeedWords * Fintype.card SaltWords))

abbrev Index := (SeedWords × SaltWords) × Rank a Q input

def coin : Draw :=
  let dk := decoded a Q input
  let zero : Fin dk.N := ⟨0, dk.hN⟩
  letI : Nonempty (Index a Q input) :=
    ⟨Marginal.slots dk (flat a Q input) 0 (fun _ => 0) zero⟩
  Draw.uniform (Index a Q input)

def decode (raw : RawTable) (h : Tables (domain a Q)) (c : Index a Q input) : Payload :=
  (decoded a Q input).dec raw h
    ((Marginal.rank (decoded a Q input) (flat a Q input) raw h c.1).symm c.2).val

theorem decode_label (raw : RawTable) (h : Tables (domain a Q)) (c : Index a Q input) :
    Marginal.label (decode a Q input raw h c) = c.1 :=
  ((Marginal.rank (decoded a Q input) (flat a Q input) raw h c.1).symm c.2).property

/-- The old and new ranks decode the same payload at a fixed seed and salt. -/
def rankTransport (f : SeedFactory a Q input (coin a Q input) Supplier.Var)
    (i : (base (domain a Q) (coin a Q input)).I)
    (seed : f.seed i.2.1 = i.2.1.1.1) : Equiv.Perm (Rank a Q input) :=
  Marginal.seedSaltRankTransport (decoded a Q input) (flat a Q input)
    i.1.1 i.2.2
    (f.record i).posteriorOrdinary i.2.1.1
    (fun j => (f.ordinary_kernel i _ ((congrArg Prod.fst j.property).trans seed.symm)).symm)

theorem rankTransport_decode (f : SeedFactory a Q input (coin a Q input) Supplier.Var)
    (i : (base (domain a Q) (coin a Q input)).I)
    (seed : f.seed i.2.1 = i.2.1.1.1) (r : Rank a Q input) :
    decode a Q input i.1.1 (f.record i).posteriorOrdinary
        (i.2.1.1, rankTransport a Q input f i seed r) =
      decode a Q input i.1.1 i.2.2 (i.2.1.1, r) :=
  Marginal.seedSaltRankTransport_dec (decoded a Q input) (flat a Q input)
    i.1.1 i.2.2
    (f.record i).posteriorOrdinary i.2.1.1
    (fun j => (f.ordinary_kernel i _ ((congrArg Prod.fst j.property).trans seed.symm)).symm) r

def zeroRank : Rank a Q input :=
  (Marginal.slots (decoded a Q input) (flat a Q input) 0 (fun _ => 0)
    ⟨0, (decoded a Q input).hN⟩).2

abbrev SourceIndex := (base (domain a Q) (coin a Q input)).I

section Realign

variable (f : SeedFactory a Q input (coin a Q input) Supplier.Var)
    (seed : ∀ c, f.seed c = c.1.1)

private def fibrePerm (raw : RawTable × Unit) (c : SeedWords × SaltWords)
    (x : Tables (domain a Q)) : Equiv.Perm (Rank a Q input) :=
  rankTransport a Q input f ⟨raw, (c, zeroRank a Q input), x⟩ (seed _)

def realign : Equiv.Perm (SourceIndex a Q input) where
  toFun i := ⟨i.1, (i.2.1.1, fibrePerm a Q input f seed i.1 i.2.1.1 i.2.2 i.2.1.2), i.2.2⟩
  invFun i := ⟨i.1, (i.2.1.1, (fibrePerm a Q input f seed i.1 i.2.1.1 i.2.2).symm i.2.1.2), i.2.2⟩
  left_inv := by rintro ⟨raw, ⟨label, rank⟩, x⟩; simp
  right_inv := by rintro ⟨raw, ⟨label, rank⟩, x⟩; simp

theorem realign_weight (i : SourceIndex a Q input) :
    (base (domain a Q) (coin a Q input)).wt (realign a Q input f seed i) =
      (base (domain a Q) (coin a Q input)).wt i := rfl

theorem realign_decode
    (independent : ∀ (i : SourceIndex a Q input) (r : Rank a Q input),
      (f.record ⟨i.1, (i.2.1.1, r), i.2.2⟩).posteriorOrdinary =
        (f.record i).posteriorOrdinary)
    (i : SourceIndex a Q input) :
    let j := realign a Q input f seed i
    decode a Q input j.1.1 (f.record j).posteriorOrdinary j.2.1 =
      decode a Q input i.1.1 i.2.2 i.2.1 := by
  change decode a Q input i.1.1
    (f.record ⟨i.1, (i.2.1.1, _), i.2.2⟩).posteriorOrdinary
    (i.2.1.1, fibrePerm a Q input f seed i.1 i.2.1.1 i.2.2 i.2.1.2) = _
  rw [independent i _, ← independent i (zeroRank a Q input)]
  exact rankTransport_decode a Q input f
    ⟨i.1, (i.2.1.1, zeroRank a Q input), i.2.2⟩ (seed _) i.2.1.2

end Realign

variable (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (game : Game _root_.Alias29.Digest.Answer) (shell : Panel _root_.Alias29.U2752.SignerLog.sub.sizes Empty)
    (tree : Raw _root_.Alias29.U2752.SignerLog.sub.sizes Bool) (rule : ReturnChoice.Source.ReceiptRule)

def row (u : Snapshot (domain a Q) (coin a Q input)) : SignedRow Supplier.Var :=
  let payload := decode a Q input u.raw u.posteriorOrdinary u.privateCoin
  Snapshot.posteriorRowWith a Q input u payload owner baseMenu game shell tree rule

def factory (extra : (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry _root_.Alias29.U2752.SignerLog.sub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q)) :
    SeedFactory a Q input (coin a Q input) Supplier.Var where
  seed c := c.1.1
  extra c := extra c.1
  service u :=
    ServiceRecord.fromInstalledRow
      (row a Q input owner baseMenu game shell tree rule u) (u.reference (bank a Q))
      ((u.moved (bank a Q)).symm.trans (target u)) (bid u) (complete u)

theorem factory_reference_congr
    (extra : (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry _root_.Alias29.U2752.SignerLog.sub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q))
    (i : (base (domain a Q) (coin a Q input)).I) (r : Rank a Q input) :
    let f := factory a Q input owner baseMenu game shell tree rule extra target bid complete
    (f.record ⟨i.1, (i.2.1.1, r), i.2.2⟩).reference (bank a Q) =
      (f.record i).reference (bank a Q) := rfl

theorem factory_ordinary_congr
    (extra : (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry _root_.Alias29.U2752.SignerLog.sub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q))
    (i : (base (domain a Q) (coin a Q input)).I) (r : Rank a Q input) :
    let f := factory a Q input owner baseMenu game shell tree rule extra target bid complete
    (f.record ⟨i.1, (i.2.1.1, r), i.2.2⟩).posteriorOrdinary =
      (f.record i).posteriorOrdinary := rfl

theorem factory_address
    (extra : (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry _root_.Alias29.U2752.SignerLog.sub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q))
    (u : Snapshot (domain a Q) (coin a Q input)) :
    (factory a Q input owner baseMenu game shell tree rule extra target bid complete).core.address u =
      target u := by
  change (u.moved (bank a Q)).trans ((u.moved (bank a Q)).symm.trans (target u)) = target u
  apply Equiv.ext
  intro d
  simp

section SourceMean

open Finset
open Alias29.U2754.Images (unpackCoefficients)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (Pool Tickets rawMass raw_nn raw_one tickets_mean tickets_pos prodMean ignoreMean)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (coinSample)
open scoped BigOperators

private theorem slot_mean (raw : RawTable) (h : Tables (domain a Q)) (H : Payload → ℚ) :
    (𝔼 c : Index a Q input, H (decode a Q input raw h c)) =
      𝔼 j : Fin (decoded a Q input).N, H ((decoded a Q input).dec raw h j) := by
  let e := Marginal.slots (decoded a Q input) (flat a Q input) raw h
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← Fintype.card_congr e]
  exact congrArg (fun z : ℚ => z / Fintype.card (Fin (decoded a Q input).N))
    (Equiv.sum_comp e.symm (fun j => H ((decoded a Q input).dec raw h j)))

def originalMean (G : RawTable → Tables (domain a Q) → Payload → ℚ) : ℚ :=
  ∑ raw : RawTable, rawMass unpackCoefficients raw *
    (𝔼 h : Tables (domain a Q), 𝔼 j : Fin (decoded a Q input).N,
      G raw h ((decoded a Q input).dec raw h j))

theorem installed_pool_mean (G : RawTable → Tables (domain a Q) → Payload → ℚ) :
    (𝔼 t : Pool a (domain a Q) (Fin (decoded a Q input).N),
      G t.1.1 t.2.1 ((decoded a Q input).dec t.1.1 t.2.1 t.2.2.2)) =
        originalMean a Q input G := by
  let w := (coinSample a).law
  letI : Nonempty (Tickets w.wt) :=
    tickets_pos w.wt w.pos w.unit
  haveI : Nonempty RawTable := ⟨0⟩
  unfold originalMean
  rw [prodMean, tickets_mean _ (raw_nn unpackCoefficients) (raw_one unpackCoefficients)]
  refine sum_congr rfl fun raw _ => ?_
  congr 1
  rw [prodMean]
  apply congrArg (fun H : Tables (domain a Q) → ℚ => univ.expect H)
  funext h
  rw [prodMean]
  exact ignoreMean _

theorem uniform_base_mean {D : Finset Query} {X : Type} [Fintype X] [Nonempty X]
    (G : RawTable → Tables D → X → ℚ) :
    (∑ i : (base D (Draw.uniform X)).I, (base D (Draw.uniform X)).wt i * G i.1.1 i.2.2 i.2.1) =
      ∑ raw : RawTable, rawMass unpackCoefficients raw * (𝔼 h : Tables D, 𝔼 c : X, G raw h c) := by
  rw [Fintype.sum_sigma]
  change (∑ rs : RawTable × Unit, ∑ j : Σ _ : X, Tables D,
    (Root.prior unpackCoefficients rs * (1 / Fintype.card X) *
      (1 / Fintype.card (Tables D))) * G rs.1 j.2 j.1) = _
  simp only [Fintype.sum_sigma]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  refine sum_congr rfl fun raw _ => ?_
  have prior : Root.prior unpackCoefficients (raw, ()) = rawMass unpackCoefficients raw := by
    unfold Root.prior Root.layouts Root.fibre rawMass
    simp only [Fintype.card_unit, Nat.cast_one, mul_one, div_eq_mul_inv, one_mul, mul_inv_rev]
    ring
  rw [prior, sum_comm]
  simp only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, one_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun h _ => sum_congr rfl fun c _ => ?_
  ring

private theorem early_slot_mean (G : RawTable → Tables (domain a Q) → Payload → ℚ) :
    (∑ i : SourceIndex a Q input, (base _ (coin a Q input)).wt i *
      G i.1.1 i.2.2 (decode a Q input i.1.1 i.2.2 i.2.1)) = originalMean a Q input G := by
  letI : Nonempty (Index a Q input) := ⟨((0, 0), zeroRank a Q input)⟩
  refine (uniform_base_mean (fun raw h c => G raw h (decode a Q input raw h c))).trans ?_
  unfold originalMean
  refine sum_congr rfl fun raw _ => ?_
  congr 1
  apply congrArg (fun H : Tables (domain a Q) → ℚ => univ.expect H)
  funext h
  exact slot_mean a Q input raw h (G raw h)

theorem measured_source_mean (f : SeedFactory a Q input (coin a Q input) Supplier.Var)
    (seed : ∀ c, f.seed c = c.1.1)
    (independent : ∀ (i : SourceIndex a Q input) (r : Rank a Q input),
      (f.record ⟨i.1, (i.2.1.1, r), i.2.2⟩).posteriorOrdinary = (f.record i).posteriorOrdinary)
    (G : RawTable → Tables (domain a Q) → Payload → ℚ) :
    (∑ i : SourceIndex a Q input, (base _ (coin a Q input)).wt i *
      G i.1.1 i.2.2 (decode a Q input i.1.1 (f.record i).posteriorOrdinary i.2.1)) =
        originalMean a Q input G := by
  rw [← early_slot_mean a Q input G, ← Equiv.sum_comp (realign a Q input f seed)]
  refine sum_congr rfl fun i _ => ?_
  rw [realign_weight]
  exact congrArg (fun p => (base _ (coin a Q input)).wt i * G i.1.1 i.2.2 p)
    (realign_decode a Q input f seed independent i)

end SourceMean

#print axioms installed_pool_mean
#print axioms measured_source_mean
#print axioms decode_label
#print axioms rankTransport_decode
#print axioms realign_weight
#print axioms realign_decode
#print axioms factory_ordinary_congr
#print axioms factory_reference_congr
#print axioms factory_address

end
end Uniform2752.Reader.Prep.Measure.SeedSaltBook
