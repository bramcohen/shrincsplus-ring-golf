import Uniform2754TransportBottomDriverOuterMeterPosted
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
open Channel
variable {sz : Sizes} {K : Type} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

theorem off_target (q : Query) (ho : Outside (addr q)) : atQuery c ss U q = none := by
  unfold atQuery
  dsimp only
  split
  · unfold Layout.target
    split
    · rename_i h
      obtain ⟨o,b,v,r,eq,_⟩ := h
      exact (ho b v r eq).elim
    rfl
  rfl
def gauge (x : K × Coord → Label) : Meter.Gauge K :=
  ⟨x,atQuery c ss U,off_target c ss U⟩
def flatFee (s : Session sz) := if Outside (request s) then (0:ℚ) else Probe.ceiling
theorem flat_observe (s : Session sz) (r : K × Coord → Bool) :
    Meter.unitFee (observe (s,r)) = flatFee s := by
  rcases s with ⟨t,es⟩
  cases t with
  | done => exact (if_pos no_sign).symm
  | ask | sign => rfl
theorem mark_observe (x : K × Coord → Label) (s : Session sz) (r : K × Coord → Bool) (v : Menu.Answer) :
    Meter.mark (gauge c ss U x) v (observe (s,r)) ↔ nextLabel c ss U s = some (Menu.label v) := by
  rw [nextAt]
  rcases s with ⟨t,es⟩
  cases t <;> rfl
theorem probe_lives (p : Place) (i : Fin n) (a : ℕ) (h : Adaptive.probe d (row c ss U d p) U i a) :
    ¬ Outside (request (snapshot c ss U d i.val)) := by
  obtain ⟨y,g,live,_⟩ := h
  rw [←recreate c ss U d p y g i.val i.isLt.le]
  intro out
  unfold Action.live firstOperand RequestView.parse at live
  split at live
  · rename_i e
    obtain ⟨_,b,v,r,eq,_⟩ := e
    exact out b v r eq
  simp [Layout.classify] at live
theorem flat_bound (b : Table) (i : Fin n) :
    price c ss d b U i ≤ flatFee (snapshot c ss U d i.val) := by
  unfold price Adaptive.price flatFee
  split
  · rename_i e
    obtain ⟨p,_,a,h⟩ := e
    rw [freeze] at h
    exact le_of_eq (if_neg (probe_lives c ss U d p i a h)).symm
  split
  · exact le_rfl
  exact Action.middlePair.ni
#print axioms flat_bound
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
