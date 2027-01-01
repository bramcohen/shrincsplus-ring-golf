import Uniform2752NonceMenuFreedom
import ReaderFocusedFoot2752

/-! NonceAllMask2752. -/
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
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program (queryList kth)
open Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open ReturnChoice.Source (mixedOnList)
open TopReplay (normalized keptScan mixed)
attribute [local irreducible] allTrees


namespace AllRow
variable {D : Finset Query} (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (hb : Bank.book ⊆ D) (raw : RawTable) (X : PointOwner) (b : Menu Supplier.Var)

def roots (h : Hash) := rootCells h ((normalized raw h).getD (0,0))

def menu (h : Hash) : Menu Supplier.Var :=
  let Y := PointOwner.offers input X raw h
  let c := Y.requests h
  { b with
    active := c.active
    visits := c.examined
    examined := fun x => b.examined x ∨ Y.quarter h x
    recorded := fun q => (b.recorded q ∨ DirectGate.Direct q) ∨ extraRecorded c q
    keep := fun q => (b.keep q ∨ keptScan raw h q) ∨ q ∈ roots raw h
    fixed := fun q => ((b.fixed q ∨ DirectGate.Direct q) ∨ keptScan raw h q) ∨ q ∈ roots raw h
    chainPacket := (UpperWalk.undo raw h D).packet hb }

theorem fits (h : Hash) :
    (PointOwner.offers input X raw h).Fits h (menu input hb raw X b h) where
  fixed _ hit := ⟨.inl (.inr hit),.inl (.inl (.inr hit))⟩
  visits := rfl
  active := rfl
  record p no r pos low := Or.inr ⟨p,no,r,pos,low,rfl⟩
  exam _ hit := Or.inr hit

def mask (sk : SecretKey) (t : Tables D) (q : D) : Prop :=
  let h := extend D ∅ t
  let m := menu input hb raw X b h
  q.val ∈ freeP (m.four X.seed h) (m.layer X.seed h) sk

theorem safe (sk : SecretKey) (t : Tables D) (q : D) (gen : Gen sk q.val) :
    ¬ mask input hb raw X b sk t q :=
  fun hit => (Finset.mem_filter.mp hit).2 gen

theorem attach (sk : SecretKey) (sites : ∀ a, request (installationSeed sk) a ∈ D)
    (h : Hash) :
    let m := menu input hb raw X b h
    let O := m.ordinary X.seed h
    Attached m X.seed h sk (O.installedGate D sk sites raw X.seed (fun _ => 0)) := by
  intro m O
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro q gen c dec z
  exact O.installed_seed D sk sites raw X.seed (fun _ => 0) q gen dec z

#print axioms fits
#print axioms safe
#print axioms attach
end AllRow
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
