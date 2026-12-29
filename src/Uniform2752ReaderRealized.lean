import Uniform2752ReaderPayment
import Uniform2752ReaderDispatch

/-! A target at an actual short-service read is paid by the tag. -/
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
variable {sz : ShrincsGolf.Sizes} {q : ℕ}
    (a : PhysicalTag sz Empty) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (g : Game Answer) (u : ReaderAtom q)
    (s : ReaderService.Route sz) (d : Desk sz)
open ShrincsGolf (Query)

def observedAt (i : Fin (q-4)) :=
  let o := opening (config g) u.1 u.2.1
  let p := (a.panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)
  (p.machine (a.tree pg adv q)).run a.x i.val

variable (i : Fin (q-4)) {r : Query} {k : BitVec 256 → Raw sz Bool} {es : History sz}
    {rel : Empty × Coord → Bool}

theorem quoted_at (read : a.observedAt pg adv g u i = ((Raw.ask r k,es),rel))
    (plain : ReaderService.Route.Plain r) (fresh : cached r es = none) :
    a.offerAt pg adv g u (seedBid (d.withActions s.quote).quote) i =
      (s.quote (es.map (annotate (opening (config g) u.1 u.2.1))) r).bid := by
  let o := opening (config g) u.1 u.2.1
  let w := a.observedAt pg adv g u i
  change proposed padding (seedBid (d.withActions s.quote).quote)
    (observe (session o a.panel.back w.1, w.2)) = _
  unfold w
  rw [read]
  exact s.proposed_at r d o a.panel.back es rel plain fresh (fun v => encodedTree (k v))

theorem paid_mark (read : a.observedAt pg adv g u i = ((Raw.ask r k,es),rel))
    (plain : ReaderService.Route.Plain r) (fresh : cached r es = none)
    (hit : (s.quote (es.map (annotate (opening (config g) u.1 u.2.1))) r).bid.target
      (u.2.2 (Suffix.idx i))) :
    (a.payment pg adv g u s d).event := by
  refine Or.inr ⟨i,?_⟩
  change (a.offerAt pg adv g u (seedBid (d.withActions s.quote).quote) i).target (u.2.2 (Suffix.idx i))
  rw [a.quoted_at pg adv g u s d i read plain fresh]
  exact hit

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
