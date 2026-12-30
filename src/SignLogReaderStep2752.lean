import Uniform2752PlayerPathReal
import Uniform2752ReaderPanel

/-! A sign sees its current grant. The enlarged channel and the
placed suffix retain one history. See SignLogReaderJoint2752 §1. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (DigTab frame)
open ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
attribute [local irreducible] frame

variable {sz : Sizes} {K : Type} {q : Nat} (pg : Programs sz) (sk : SecretKey) (h : Hash)
  (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)

def currentView (es : History sz) (m : Message) (rel : K × Coord → Bool) :=
  PublicRun.visible x (fun j => rel j || p.grant es m j)

theorem sign_step (m : Message) (k : Option (Signature sz) → Raw sz Bool)
    (es : History sz) (rel : K × Coord → Bool) :
    ¬ Diff pg sk h p t x ((Raw.sign m k,es),rel) ↔
      p.sign es m (currentView p x es m rel) = evalWithAnswerFn h (pg .sign (sk,m)) := by
  rw [Diff,not_not]
  let actual := evalWithAnswerFn h (pg .sign (sk,m))
  let reply := p.sign es m (currentView p x es m rel)
  let merged := fun j => rel j || p.grant es m j
  change ((k actual,Event.issue m actual :: es),merged) =
    ((k reply,Event.issue m reply :: es),merged) ↔ reply = actual
  constructor
  · intro eq
    have e := (List.cons.inj (Prod.mk.inj (Prod.mk.inj eq).1).2).1
    injection e with _ v
    exact v.symm
  · intro e
    rw [e]

theorem synchronize (P : Panel sz K) (H : DigTab) (o : Message → Lookup) (e : Tape q)
    (hp : (P.schemaAt H o).service (Panel.suffix e) = p) (i : Nat) :
    let w := Run p t x i
    (((P.channels e).responding frame H o).machine
        (reads padding (encodedTree t) 4)).run x (4+i) =
      (session o P.back w.1,w.2) := by
  subst p
  exact (P.specializes H o e).synchronize t x i

theorem issued (P : Panel sz K) (H : DigTab) (o : Message → Lookup) (e : Tape q)
    (hp : (P.schemaAt H o).service (Panel.suffix e) = p)
    (es : History sz) (m : Message) (rel : K × Coord → Bool) :
    decode (sz := sz) (((P.channels e).responding frame H o).sign
      (history o P.back es) m (currentView p x es m rel)) =
    (o m, p.sign es m (currentView p x es m rel)) := by
  subst p
  rw [(P.specializes H o e).signs,decode_encode]

#print axioms sign_step
#print axioms synchronize
#print axioms issued
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
