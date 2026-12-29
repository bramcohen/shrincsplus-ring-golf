import Uniform2752ReaderFee
import Uniform2752ReaderWalkPrice

/-! Transfer the path fee on the unannotated run to the proposed bids. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)
open ReaderService Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
open Finset
namespace PhysicalTag
variable {sz : ShrincsGolf.Sizes} {K : Type} {q : ℕ}
    (a : PhysicalTag sz K) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (g : Game Answer) (u : ReaderAtom q)
    (c : Proposal (enlarged sz) K)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (First J)

private theorem pad_annotated (o : ShrincsGolf.Message → Lookup) (back : BitVec 256)
    (w : RunState sz (K × Coord)) :
    IsPad (observe (session o back w.1, w.2)) ↔ IsPad (observe w) := by
  rcases w with ⟨⟨t, es⟩, rel⟩
  cases t <;> exact Iff.rfl

theorem offer_padding (i : Fin (q-4)) (h : IsPad (a.shortViews pg adv g u i)) :
    a.offerAt pg adv g u (seedBid c) i = silentBid 6 := by
  refine (pad_only (a.walkViews pg adv g u i) ?_ (seedBid c)).2
  let o := opening (config g) u.1 u.2.1
  let p := (a.panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)
  exact (pad_annotated o a.panel.back
    ((p.machine (a.tree pg adv q)).run a.x i.val)).mpr h

theorem short_budget :
    pathFee (a.shortViews pg adv g u) (a.offerAt pg adv g u (seedBid c)) ≤
      ∑ i, (a.offerAt pg adv g u (seedBid c) i).rate.fee :=
  path_budget _ _ (a.offer_first pg adv g u c) (a.offer_padding pg adv g u c)

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
