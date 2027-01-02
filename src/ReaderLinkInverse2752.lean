import ReaderSnapshotFrameCarry2752
import ReaderLinkDirectWord2752
import ReaderLinkBlockWitness2752
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

open _root_.Uniform2752.Reader.PM.UpperWalk
open _root_.Uniform2752.Reader.PlaceLayers (cls treesL allTrees)
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (cls_endpoint endpointClass scheduled_terminal_of_undo)
open _root_.Uniform2752.Reader.Program (queryList)
open _root_.Uniform2752.Reuse.Mask.LogRows (tau leaves q_end project endpoint)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.Shortage (Ans)
namespace Inverse
variable {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (r : RawTable) (H G : Hash)

def inverseTable (y : D → Ans) (d : D) : Ans :=
  if (cls d.val).isSome then (undo r H D).reference hb d.val else y d

theorem at_direct (y : D → Ans) (d : D) (dir : DirectGate.Direct d.val) :
    inverseTable hb r H y d = y d := by
  simp only [inverseTable,dir.2.2,Option.isSome_none,Bool.false_eq_true,if_false]

theorem at_endpoint (y : D → Ans) (l n : ℕ) (hl : l < 4) (hn : n < treesL l)
    (i : Fin (leaves l)) (j : Fin 3) :
    tau hb l n (inverseTable hb r H y) i j =
      project ((undo r H D).reference hb (q_end l n i j)) := by
  simp only [tau,inverseTable,endpoint,cls_endpoint l n hl hn i j, Option.isSome_some, if_true]

theorem at_terminal (y : D → Ans) (l n : ℕ) (hl : l < 4) (hn : n < treesL l)
    (i : Fin (leaves l)) (j : Fin 3) {q : Query}
    (seen : q ∈ queryList (TopReplay.mixed r H) (allTrees 0))
    (tag : cls q = some (endpointClass l n i j)) :
    tau hb l n (inverseTable hb r H y) i j = project (H q) := by
  rw [at_endpoint hb r H y l n hl hn i j]
  exact congrArg project (scheduled_terminal_of_undo hb (raw := r) (H := H)
    (physical := H) (fun _ _ _ _ => rfl) l n hl hn i j seen tag).symm

theorem same_reference (same : ∀ q k, cls q = some k → H q = G q)
    (q : Query) (k : ℕ) (tag : cls q = some k) :
    (undo r H D).reference hb q = (undo r G D).reference hb q := by
  have mixEq : mix (rawRef r) H = mix (rawRef r) G := by
    funext d
    unfold mix
    cases e : cls d with
    | none => rfl
    | some t => exact same d t e
  have swapEq : unmove r H q = unmove r G q := by
    unfold unmove
    rw [mixEq]
  have moved : cls (unmove r H q) = some k := by
    rw [sameMove r H hb q]
    exact movedClass r H hb q k tag
  rw [referenceAt r H hb q k tag,referenceAt r G hb q k tag,← swapEq]
  exact same _ k moved

theorem same_tau (y z : D → Ans) (same : ∀ q k, cls q = some k → H q = G q)
    (l n : ℕ) (hl : l < 4) (hn : n < treesL l) :
    tau hb l n (inverseTable hb r H y) = tau hb l n (inverseTable hb r G z) := by
  funext i j
  rw [at_endpoint hb r H y l n hl hn i j,at_endpoint hb r G z l n hl hn i j]
  exact congrArg project (same_reference hb r H G same _ _ (cls_endpoint l n hl hn i j))

#print axioms at_direct
#print axioms at_endpoint
#print axioms at_terminal
#print axioms same_reference
#print axioms same_tau
end Inverse
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
