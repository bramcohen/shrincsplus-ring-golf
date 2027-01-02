import Uniform2752NonceAllRowCompare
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

theorem stable (sk : SecretKey) (sites : ∀ a, request (installationSeed sk) a ∈ D)
    (t z : Tables D) :
    let A := mask input hb raw X b sk t
    mask input hb raw X b sk (overlay A t z) = A := by
  intro A
  let h := extend D ∅ t
  let g := extend D ∅ (overlay A t z)
  let m := menu input hb raw X b h
  let O := m.ordinary X.seed h
  let G := O.installedGate D sk sites raw X.seed (fun _ => 0)
  have att : Attached m X.seed h sk G := attach input hb raw X b sk sites h
  have off (q : Query) (mem : q ∈ D) (n : q ∉ freeP G.fams G.Δ G.sk) : g q = h q := by
    have no : ¬ A ⟨q,mem⟩ := n
    simp only [g,h,extend,dif_pos mem,overlay,if_neg no]
  have eq := (same input hb raw X b att off).free_eq (sameLabels hb X att off) sk
  exact congrArg (fun s : Finset Query => fun q : ↥D => q.val ∈ s) eq.symm

#print axioms stable
end AllRow
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
