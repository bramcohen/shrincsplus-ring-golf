import Uniform2752NoncePointMember

/-! NoncePointCache2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow

open Short2755.Primary.RootGame.FitsCert (P)
open Count (Snapshot Ordered)
open RiscvZkvm.Rv64
open Physical (Slot)
open Uniform2754.Calls.Wire (Ring)
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open Short2755.Primary.RootGame.FitsCert (P)
open ReturnChoice.Source (EligiblePaid eligiblePaid_iff_of_schedule offerCarryOf offerCarryOf_congr)


namespace PointOwner
variable {m : Menu Supplier.Var} {sk : SecretKey} {G : ReaderGateP size Empty Supplier.Var}
    {D : Finset Query} {h g : Hash} {raw : RawTable} {S : Loc → BitVec 256}

theorem protectedReads (att : Attached m S h sk G) (hb : Bank.book ⊆ D)
    (fixed : DirectGate.Fixed m) (packet : m.chainPacket = (UpperWalk.undo raw h D).packet hb)
    (off : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q) :
    TopReplay.Scheduled raw h g ∧ ∀ q, DirectGate.Direct q → g q = h q := by
  let H : Hash := fun q => if q ∈ freeP G.fams G.Δ G.sk then g q else G.T q
  have keep : Keeps G D H := fun q _ nq => if_neg nq
  have transfer (q : Query) (mem : q ∈ D) (eq : H q = h q) :
      g q = h q := by
    by_cases hit : q ∈ freeP G.fams G.Δ G.sk
    · exact (show H q = g q from if_pos hit).symm.trans eq
    · exact off q mem hit
  have sch : TopReplay.Scheduled raw h H :=
    TopReplay.scheduled att keep hb packet
  constructor
  · intro q mem k ck
    exact transfer q (hb (UpperWalk.bank (UpperWalk.step ck))) (sch q mem k ck)
  · intro q dir
    exact transfer q (hb (Bank.included dir.1))
      (DirectGate.read att keep hb fixed dir)


variable (input : ShrincsGolf.Input legacy2752.sizes .sign) (X : PointOwner)

def offers (r : RawTable) (u : Hash) : PointOwner :=
  { X with
    start := fun p => jointOwnerStartAt input p (offerCarryOf r u p)
    higher := fun p => ∃ x : Paid, x.p = p ∧ EligiblePaid r u x }

theorem offers_eq (sch : TopReplay.Scheduled raw h g)
    (dir : ∀ q, DirectGate.Direct q → g q = h q) :
    offers input X raw g = offers input X raw h := by
  have carry := funext (offerCarryOf_congr sch dir)
  have higher : (fun p => ∃ x : Paid, x.p = p ∧ EligiblePaid raw g x) =
      (fun p => ∃ x : Paid, x.p = p ∧ EligiblePaid raw h x) := by
    funext p
    exact propext (exists_congr fun x =>
      and_congr_right fun _ => (eligiblePaid_iff_of_schedule sch dir x).symm)
  unfold offers
  rw [carry,higher]

theorem offersOffMask (fit : (offers input X raw h).Fits h m)
    (att : Attached m X.seed h sk G) (hb : Bank.book ⊆ D)
    (packet : m.chainPacket = (UpperWalk.undo raw h D).packet hb)
    (off : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q) :
    let Y := offers input X raw g
    let Z := offers input X raw h
    Y.table g = Z.table h ∧ Y.requests g = Z.requests h ∧ Y.quarter g = Z.quarter h := by
  obtain ⟨sch,dir⟩ := protectedReads att hb fit.fixed packet off
  dsimp only
  rw [offers_eq input X sch dir]
  exact pointCacheOffMask fit att hb off

#print axioms protectedReads
#print axioms offers_eq
#print axioms offersOffMask
end PointOwner

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))

theorem pointAt_offers (t : Member F T a D R) :
    PointOwner.offers input (pointAt d f t) t.val.2.1.1 (ordinaryHash t) =
      pointAt d (offerInputs input f) t := rfl

#print axioms pointAt_offers
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
