import ReaderLinkPopulation2752
import ReaderPlace2752

/-! ReaderLinkSchedule2752. -/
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

variable {N : ℕ}

open _root_.Alias29.U2752.Coupled (Adaptive dest_fresh)
open Uniform2754.Compiler
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Channel Channel.Live

structure PacketRule where
  prescribed : Query → Option Answer
  next : Query → Answer → Option Query
  recover : Query → Query → Answer
  decode : ∀ q a r, next q a = some r → a = recover q r

def fromAdaptive (rule : PacketRule) {F : Finset Query}
    (S : Adaptive (A := BitVec 256) F N) : Schedule N where
  ask i t := S.k ((words N).symm t) i
  past := by
    intro i j le t a
    apply S.pre
    intro k lt
    change BitVec.ofFin (Function.update t j a k) = BitVec.ofFin (t k)
    rw [Function.update_of_ne (lt_of_lt_of_le lt le).ne]
  once := fun t i j q => S.distinct ((words N).symm t) i j q
  prescribed := rule.prescribed
  next := rule.next
  recover := rule.recover
  decode := rule.decode

variable {sz : Sizes} {K V : Type} (rule : PacketRule)
    (G : ReaderGateP sz K V) (t : Raw sz Bool) (x : K × Coord → Label)

def installedSchedule (n : ℕ) : Schedule n :=
  fromAdaptive rule (sched (schema G.Δ).service (N0 G.Δ (N1 G.fams)) t x G.sk
    (uses_schema (schema G.Δ)))

theorem installedAsk (d : Tp N) (i : Fin N) :
    (installedSchedule rule G t x N).ask i (words N d) =
      firstAt (N0 G.Δ (N1 G.fams)) G.sk (Run ((schema G.Δ).service d) t x i.val) := by
  have gd := gate_disj4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.Δ G.rs G.us
  have fr := free_none G.Δ (N1 G.fams) x (other_disj G.fams G.Δ gd)
    (other_free G.fams G.bg G.Δ x G.ho)
  change firstAt (N0 G.Δ (N1 G.fams)) G.sk (Run (withTape (schema G.Δ).service (N0 G.Δ (N1 G.fams)) d) t x i.val) = _
  rw [run_eq (schema G.Δ) (N0 G.Δ (N1 G.fams)) t x fr]

theorem installedAsk_iff (d : Tp N) (i : Fin N) (q : Query) :
    (installedSchedule rule G t x N).ask i (words N d) = some q ↔
      ∃ k es rel, Run ((schema G.Δ).service d) t x i.val = ((Raw.ask q k,es),rel) ∧
        q ∈ Nfree (N0 G.Δ (N1 G.fams)) G.sk ∧ cached q es = none := by
  rw [installedAsk]
  refine ⟨firstAt_some _ _,?_⟩
  rintro ⟨k,es,rel,eq,free,fresh⟩
  rw [eq,firstAt,if_pos ⟨free,fresh⟩]

theorem installedAnswer (T : Query → BitVec 256) (d : Tp N) (i : Fin N) {q : Query}
    (hit : (installedSchedule rule G t x N).ask i (words N d) = some q) :
    (destS (schema G.Δ) (N0 G.Δ (N1 G.fams)) t x G.sk T d q).toFin = words N d i := by
  have eq := dest_fresh (sched (schema G.Δ).service (N0 G.Δ (N1 G.fams)) t x G.sk
    (uses_schema (schema G.Δ))) T d (j := i) (q := q) hit
  exact congrArg BitVec.toFin eq

#print axioms installedAsk
#print axioms installedAsk_iff
#print axioms installedAnswer
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
