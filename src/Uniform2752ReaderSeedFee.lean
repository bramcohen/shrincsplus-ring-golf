import Uniform2752ReaderCoverage
import Uniform2752ReaderSeedBid

/-! On the short physical walk the total proposed fee includes one
floor fee per uncached seed-form read. All remaining bid fees are
summed on the complement, including padding if it occurs again. -/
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

def shortViews :=
  let o := opening (config g) u.1 u.2.1
  let p := (a.panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)
  states a.x p (a.tree pg adv q) (q-4)

theorem offer_first (i : Fin (q-4)) (h : First (a.shortViews pg adv g u i)) :
    a.offerAt pg adv g u (seedBid c) i = silentBid 6 := by
  apply seed_first
  let o := opening (config g) u.1 u.2.1
  let p := (a.panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)
  exact (first_annotated o a.panel.back
    ((p.machine (a.tree pg adv q)).run a.x i.val)).mpr h

theorem seed_fee :
    (∑ i, (a.offerAt pg adv g u (seedBid c) i).rate.fee) =
      floorQ * (J (a.shortViews pg adv g u) : ℚ) +
        ∑ i ∈ univ.filter (fun i => ¬ First (a.shortViews pg adv g u i)),
          (a.offerAt pg adv g u (seedBid c) i).rate.fee := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => First (a.shortViews pg adv g u i))]
  refine congrArg (fun x : ℚ => x + _) ?_
  calc
    _ = ∑ _i ∈ univ.filter (fun i => First (a.shortViews pg adv g u i)), floorQ := by
      refine sum_congr rfl fun i hi => ?_
      rw [a.offer_first pg adv g u c i (mem_filter.mp hi).2]
      rfl
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
