import Uniform2752NonceAllRowMenu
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

variable {h g : Hash} {sk : SecretKey} {G : ReaderGateP size Empty Supplier.Var}

theorem undoPacket (h : Hash) : (UpperWalk.undo raw h D).packet hb =
    UpperWalk.packet 0 (mixed raw h) :=
  UpperWalk.recover (UpperWalk.undo raw h D) hb h
    (fun u k tag _ => UpperWalk.undoPlaced raw h hb u k tag)

theorem same (att : Attached (menu input hb raw X b h) X.seed h sk G)
    (off : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q) :
    Freedom.Same (menu input hb raw X b h) (menu input hb raw X b g) := by
  have fit := fits input hb raw X b h
  have sch := (PointOwner.protectedReads (raw := raw) att hb fit.fixed rfl off).1
  obtain ⟨_,req,exam⟩ := PointOwner.offersOffMask input X fit att hb rfl off
  have scan (q : Query) (mem : keptScan raw h q) : h q = g q :=
    (TopReplay.scanRead_of_agrees_off_free att hb (r := raw)
      (fun _ u => ⟨.inl (.inr u),.inl (.inr u)⟩) g off q mem).symm
  have pair := extra_scan_fixed (r := raw) (h := h) (g := g)
    (fun q m => mixedOnList sch q (TopReplay.firstTree _ q m)) scan
  have root : roots raw h = roots raw g := by
    unfold roots
    rw [← pair.1]
    exact (packetRoot_eq _ (rootRead_of_agrees_off_free att hb ((normalized raw h).getD (0,0))
      (fun _ u => ⟨.inr u,.inr u⟩) g off)).1
  have pk : (UpperWalk.undo raw h D).packet hb = (UpperWalk.undo raw g D).packet hb := by
    rw [undoPacket hb raw h,undoPacket hb raw g]
    exact (scheduledPackets sch).2
  constructor <;> dsimp only [menu] <;> simp only [req,exam,pair.2,root,pk]

include hb in
theorem sameLabels {m : Menu Supplier.Var} (att : Attached m X.seed h sk G)
    (off : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q) :
    U X.seed h = U X.seed g := by
  let H : Hash := fun q => if q ∈ D ∧ q ∉ freeP G.fams G.Δ G.sk then G.T q else g q
  have keep : Keeps G D H := fun q m n => if_pos ⟨m,n⟩
  have cover (c : DCell) : deepQuery c ∈ D := hb (Bank.included rfl)
  apply labels_eq
  intro l ok ns
  have eq := readDeep att keep cover l ok ns
  let q := packet (U X.seed h) l
  by_cases hit : q ∈ D ∧ q ∉ freeP G.fams G.Δ G.sk
  · exact (off q hit.1 hit.2).symm
  · exact eq.symm.trans (show H q = g q from if_neg hit)

#print axioms undoPacket
#print axioms same
#print axioms sameLabels
end AllRow
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
