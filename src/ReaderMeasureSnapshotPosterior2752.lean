import ReaderMeasureInstalledService2752
import Uniform2752NonceInstalledPosterior
import Uniform2752NonceAllRowCompare
import Uniform2752NoncePrefixMask
import Uniform2752NonceOwnerActive

/-! The paid posterior and row recipe over a measured snapshot. -/
namespace Uniform2752.Reader.ConcreteKernel.DecodedKernel

open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000

variable {B X : Type} [Fintype B] [Fintype X] {D : Finset Query}
    {K : B → Tables D → X → ℚ} (dk : DecodedKernel K)
    (b : B) (old reference : Tables D)

theorem fiberImage_injective (i j : Fin dk.N)
    (wi : K b reference (dk.dec b old i) = K b old (dk.dec b old i))
    (wj : K b reference (dk.dec b old j) = K b old (dk.dec b old j))
    (same : (dk.fiberEquiv b old reference (dk.dec b old i) wi ⟨i,rfl⟩).1 =
      (dk.fiberEquiv b old reference (dk.dec b old j) wj ⟨j,rfl⟩).1) : i = j := by
  have readI := (dk.fiberEquiv b old reference (dk.dec b old i) wi ⟨i,rfl⟩).2
  have readJ := (dk.fiberEquiv b old reference (dk.dec b old j) wj ⟨j,rfl⟩).2
  have payload : dk.dec b old j = dk.dec b old i := by
    rw [← readJ, ← readI, same]
  have castMove (x : X) (readJ : dk.dec b old j = x)
      (weight : K b reference x = K b old x) :
      (dk.fiberEquiv b old reference x weight ⟨j,readJ⟩).1 =
        (dk.fiberEquiv b old reference (dk.dec b old j) wj ⟨j,rfl⟩).1 := by
    cases readJ
    rfl
  have sameFiber :
      dk.fiberEquiv b old reference (dk.dec b old i) wi ⟨i,rfl⟩ =
        dk.fiberEquiv b old reference (dk.dec b old i) wi ⟨j,payload⟩ := by
    apply Subtype.ext
    exact same.trans (castMove _ payload _).symm
  exact congrArg Subtype.val ((dk.fiberEquiv b old reference _ wi).injective sameFiber)

/-- Move the uniform slot while preserving the decoded payload. Only an
equality at each realized old value is needed. -/
def slotTransport (weights : ∀ i : Fin dk.N,
    K b reference (dk.dec b old i) = K b old (dk.dec b old i)) : Equiv.Perm (Fin dk.N) := by
  let move (i : Fin dk.N) : Fin dk.N :=
    (dk.fiberEquiv b old reference (dk.dec b old i) (weights i) ⟨i, rfl⟩).1
  refine Equiv.ofBijective move (Finite.injective_iff_bijective.mp ?_)
  intro i j same
  exact dk.fiberImage_injective b old reference i j (weights i) (weights j) same

theorem slotTransport_dec (weights : ∀ i : Fin dk.N,
    K b reference (dk.dec b old i) = K b old (dk.dec b old i)) (i : Fin dk.N) :
    dk.dec b reference (dk.slotTransport b old reference weights i) = dk.dec b old i :=
  (dk.fiberEquiv b old reference (dk.dec b old i) (weights i) ⟨i,rfl⟩).2

#print axioms slotTransport_dec

end
end Uniform2752.Reader.ConcreteKernel.DecodedKernel

namespace Uniform2752.Reader.ConcreteKernel.Marginal

open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000

variable {B S A Y : Type} [Fintype B] [Fintype S] [Fintype A] [Fintype Y]
    [Nonempty S] [Nonempty A] {D : Finset Query}
    {K : B → Tables D → S × A × Y → ℚ} (dk : DecodedKernel K) (flat : Flat K)
    (b : B) (old reference : Tables D) (p : S × A)
    (weights : ∀ i : {i : Fin dk.N // label (dk.dec b old i) = p},
      K b reference (dk.dec b old i.val) = K b old (dk.dec b old i.val))

private def transportSeedSaltFiber (i : {i : Fin dk.N // label (dk.dec b old i) = p}) :
    {j : Fin dk.N // label (dk.dec b reference j) = p} :=
  let j := dk.fiberEquiv b old reference (dk.dec b old i.val) (weights i) ⟨i.val,rfl⟩
  ⟨j.val, (congrArg label j.property).trans i.property⟩

/-- Hold the already sampled seed and salt fixed while transporting
the remaining uniform rank. -/
def seedSaltRankTransport : Equiv.Perm (Fin (dk.N / (Fintype.card S * Fintype.card A))) := by
  let source := rank dk flat b old p
  let target := rank dk flat b reference p
  let move i := target (transportSeedSaltFiber dk b old reference p weights (source.symm i))
  refine Equiv.ofBijective move (Finite.injective_iff_bijective.mp ?_)
  intro i j same
  apply source.symm.injective
  apply Subtype.ext
  exact dk.fiberImage_injective b old reference (source.symm i).val (source.symm j).val
    (weights (source.symm i)) (weights (source.symm j))
    (congrArg Subtype.val (target.injective same))

theorem seedSaltRankTransport_dec (i : Fin (dk.N / (Fintype.card S * Fintype.card A))) :
    dk.dec b reference
      ((rank dk flat b reference p).symm (seedSaltRankTransport dk flat b old reference p weights i)).val =
    dk.dec b old ((rank dk flat b old p).symm i).val := by
  let oldSlot := (rank dk flat b old p).symm i
  change dk.dec b reference ((rank dk flat b reference p).symm
    (rank dk flat b reference p (transportSeedSaltFiber dk b old reference p weights oldSlot))).val =
      dk.dec b old oldSlot.val
  rw [Equiv.symm_apply_apply]
  exact (dk.fiberEquiv b old reference (dk.dec b old oldSlot.val) (weights oldSlot) ⟨oldSlot.val,rfl⟩).2

#print axioms seedSaltRankTransport_dec

end
end Uniform2752.Reader.ConcreteKernel.Marginal

namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (result)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.PM (packets)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (decoded kernel Payload)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

variable (a : Adversary signSub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

def posteriorCoin : Draw :=
  let dk := decoded a Q input
  letI : Nonempty (Fin dk.N) := ⟨⟨0, dk.hN⟩⟩
  Draw.uniform (Fin dk.N)

def posteriorTable (u : Snapshot (domain a Q) (posteriorCoin a Q input)) : Tables (domain a Q) :=
  fun d => u.reference (bank a Q) d.val

def posteriorPayload (u : Snapshot (domain a Q) (posteriorCoin a Q input)) : Payload :=
  (decoded a Q input).dec u.raw (posteriorTable a Q input u) u.privateCoin

theorem posteriorPayload_transport (u : Snapshot (domain a Q) (posteriorCoin a Q input))
    (old : Tables (domain a Q))
    (weights : ∀ i : Fin (decoded a Q input).N,
      kernel a Q input u.raw (posteriorTable a Q input u)
          ((decoded a Q input).dec u.raw old i) =
        kernel a Q input u.raw old ((decoded a Q input).dec u.raw old i))
    (i : Fin (decoded a Q input).N)
    (slot : u.privateCoin =
      (decoded a Q input).slotTransport u.raw old (posteriorTable a Q input u) weights i) :
    posteriorPayload a Q input u = (decoded a Q input).dec u.raw old i := by
  unfold posteriorPayload
  rw [slot]
  exact (decoded a Q input).slotTransport_dec u.raw old (posteriorTable a Q input u) weights i

theorem placed_chainPacket (u : Snapshot (domain a Q) (posteriorCoin a Q input))
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    (SignedRow.AllRow.menu input (bank a Q) u.raw owner baseMenu (u.placed (bank a Q))).chainPacket =
      u.packet (bank a Q) := by
  change (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.placed (bank a Q)) (domain a Q)).packet
    (bank a Q) = u.packet (bank a Q)
  rw [SignedRow.AllRow.undoPacket (bank a Q) u.raw (u.placed (bank a Q))]
  exact (Uniform2752.Reader.PM.UpperWalk.recover u (bank a Q) (u.placed (bank a Q))
    (fun _ _ _ _ => rfl)).symm

private def posteriorSourceAt {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (h : Hash) :
    ReturnChoice.Source Supplier.Var :=
  let menu := SignedRow.AllRow.menu input (bank a Q) u.raw
    {owner with seed := payload.1} baseMenu h
  { menu := { menu with chainPacket := u.packet (bank a Q) }
    seed := payload.1
    hash := h
    raw := u.raw
    salt := payload.2.1
    pair := (normalized u.raw h).getD (0,0) }

def posteriorSourceWith {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    ReturnChoice.Source Supplier.Var :=
  posteriorSourceAt a Q input u payload owner baseMenu (u.reference (bank a Q))

def posteriorPlacedSourceWith {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    ReturnChoice.Source Supplier.Var :=
  posteriorSourceAt a Q input u payload owner baseMenu (u.placed (bank a Q))

private theorem posteriorSourceAt_ownerFit {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (h : Hash) :
    let Y := SignedRow.PointOwner.offers input {owner with seed := payload.1} u.raw h
    Y.Fits h (posteriorSourceAt a Q input u payload owner baseMenu h).menu := by
  intro Y
  have fit := SignedRow.AllRow.fits input (bank a Q) u.raw
    {owner with seed := payload.1} baseMenu h
  exact ⟨fit.fixed,fit.visits,fit.active,fit.record,fit.exam⟩

theorem posteriorSourceWith_fixed {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    DirectGate.Fixed (posteriorSourceWith a Q input u payload owner baseMenu).menu :=
  (posteriorSourceAt_ownerFit a Q input u payload owner baseMenu (u.reference (bank a Q))).fixed

theorem posteriorPlacedSourceWith_fixed {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    DirectGate.Fixed (posteriorPlacedSourceWith a Q input u payload owner baseMenu).menu :=
  (posteriorSourceAt_ownerFit a Q input u payload owner baseMenu (u.placed (bank a Q))).fixed

theorem posteriorPlacedSourceWith_repeats_of_inactive {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (p : Place) :
    let h := u.placed (bank a Q)
    let Y := SignedRow.PointOwner.offers input {owner with seed := payload.1} u.raw h
    let z := ordinaryZeros Y.seed h p
    let l := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.labels p (fun r => h (ringQuery r))
    let v : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Tuple p := fun j => h (ringQuery (packets p z j))
    (∃ e, Y.table h p = some e) →
      ¬ (posteriorPlacedSourceWith a Q input u payload owner baseMenu).menu.active p →
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.repeatsAt l v := by
  intro h Y z l v success inactive
  obtain ⟨e,seen⟩ := success
  let cache := Y.requests h
  have yes : cache.success p := ⟨e,seen⟩
  have extraction : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Extracts cache p (Y.vector h p) :=
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.extract (b := cache) (Y.vector h) seen (fun _ => rfl)
  have fit : Y.Fits h (posteriorPlacedSourceWith a Q input u payload owner baseMenu).menu :=
    posteriorSourceAt_ownerFit a Q input u payload owner baseMenu h
  have off : ¬ cache.active p := by
    intro live
    apply inactive
    rw [fit.active]
    exact live
  exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.fromCache l v cache yes extraction off

private theorem posteriorSourceAt_activeObservation {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (h : Hash) {x : Paid}
    (eligible : ReturnChoice.Source.EligiblePaid u.raw h x)
    (active : (posteriorSourceAt a Q input u payload owner baseMenu h).menu.active x.p) :
    (posteriorSourceAt a Q input u payload owner baseMenu h).ActiveObservation
      x.p (result x .ht0).2.2 := by
  let s := posteriorSourceAt a Q input u payload owner baseMenu h
  let Y := SignedRow.PointOwner.offers input {owner with seed := payload.1} u.raw h
  have fit : Y.Fits h s.menu := posteriorSourceAt_ownerFit a Q input u payload owner baseMenu h
  have carry : (ReturnChoice.Source.offerCarryOf u.raw h x.p).val =
      (result x .ht0).2.2 := by
    let e : ∃ other : Paid, other.p = x.p ∧ ReturnChoice.Source.EligiblePaid u.raw h other :=
      ⟨x,rfl,eligible⟩
    unfold ReturnChoice.Source.offerCarryOf
    rw [dif_pos e]
    exact e.choose_spec.2.carry eligible e.choose_spec.1
  have live : (Y.requests h).active x.p := fit.active ▸ active
  obtain ⟨e,yes⟩ := live.1
  obtain ⟨seek,high,_⟩ :=
    SignedRow.ownerStartAt_spec input x.p (ReturnChoice.Source.offerCarryOf u.raw h x.p)
  rw [carry] at seek
  exact ⟨Y.start x.p,input,Y.higher x.p,e,seek,high,yes,fit.examinedRank live yes⟩

theorem posteriorSourceWith_activeObservation {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) {x : Paid}
    (eligible : ReturnChoice.Source.EligiblePaid u.raw (u.reference (bank a Q)) x)
    (active : (posteriorSourceWith a Q input u payload owner baseMenu).menu.active x.p) :
    (posteriorSourceWith a Q input u payload owner baseMenu).ActiveObservation
      x.p (result x .ht0).2.2 :=
  posteriorSourceAt_activeObservation a Q input u payload owner baseMenu
    (u.reference (bank a Q)) eligible active

theorem posteriorPlacedSourceWith_activeObservation {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) {x : Paid}
    (eligible : ReturnChoice.Source.EligiblePaid u.raw (u.placed (bank a Q)) x)
    (active : (posteriorPlacedSourceWith a Q input u payload owner baseMenu).menu.active x.p) :
    (posteriorPlacedSourceWith a Q input u payload owner baseMenu).ActiveObservation
      x.p (result x .ht0).2.2 :=
  posteriorSourceAt_activeObservation a Q input u payload owner baseMenu
    (u.placed (bank a Q)) eligible active

theorem posteriorSourceWith_reachedObservation {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (pack : u.packet (bank a Q) =
      (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.reference (bank a Q))
        (domain a Q)).packet (bank a Q)) :
    (posteriorSourceWith a Q input u payload owner baseMenu).ReachedObservation (domain a Q) := by
  intro trial m sig reached q key r atQ calls paid active
  have eligible := atQ.eligiblePaid reached (bank a Q)
    (posteriorSourceWith_fixed a Q input u payload owner baseMenu) pack
  exact posteriorSourceWith_activeObservation a Q input u payload owner baseMenu eligible active

private def posteriorRowForSource (payload : Payload) (source : ReturnChoice.Source Supplier.Var)
    (game : Game _root_.Alias29.Digest.Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : ReturnChoice.Source.ReceiptRule) :
    SignedRow Supplier.Var :=
  let shell := match payload.2.2.2.2 with
    | none => shell
    | some selector => {shell with selector := selector}
  { signing :=
      { game := game
        pair := source.pair
        rows := source.reachedTableBy (domain a Q) rule
        salt := source.salt
        shell := shell
        selector := none
        accepted := source.Wins (domain a Q) }
    input := source.menu
    seed := source.seed
    tree := tree }

def posteriorRowWith {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (game : Game _root_.Alias29.Digest.Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : ReturnChoice.Source.ReceiptRule) :
    SignedRow Supplier.Var :=
  posteriorRowForSource a Q payload (posteriorSourceWith a Q input u payload owner baseMenu)
    game shell tree rule

def posteriorPlacedRowWith {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (game : Game _root_.Alias29.Digest.Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : ReturnChoice.Source.ReceiptRule) :
    SignedRow Supplier.Var :=
  posteriorRowForSource a Q payload (posteriorPlacedSourceWith a Q input u payload owner baseMenu)
    game shell tree rule

def posteriorSource (u : Snapshot (domain a Q) (posteriorCoin a Q input))
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    ReturnChoice.Source Supplier.Var :=
  posteriorSourceWith a Q input u (posteriorPayload a Q input u) owner baseMenu

def posteriorRow (u : Snapshot (domain a Q) (posteriorCoin a Q input))
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (game : Game _root_.Alias29.Digest.Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : ReturnChoice.Source.ReceiptRule) :
    SignedRow Supplier.Var :=
  posteriorRowWith a Q input u (posteriorPayload a Q input u)
    owner baseMenu game shell tree rule

#print axioms posteriorPayload_transport
#print axioms placed_chainPacket
#print axioms posteriorSourceWith_fixed
#print axioms posteriorPlacedSourceWith_fixed
#print axioms posteriorPlacedSourceWith_repeats_of_inactive
#print axioms posteriorPlacedSourceWith_activeObservation
#print axioms posteriorSourceWith_activeObservation
#print axioms posteriorSourceWith_reachedObservation
#print axioms posteriorRow

end
end Uniform2752.Reader.Prep.Measure.Snapshot
