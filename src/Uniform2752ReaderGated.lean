import Uniform2752ReaderSites
import Uniform2752CoupledGate

/-! Reuse gate families on the annotated issue history. Reindexing the
history changes neither decoding nor the set of free addresses. In
particular an answer cannot look up future issue tickets. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Gated
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame FibTab DigTab)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
attribute [local irreducible] frame

variable {sz : Sizes} {m : ℕ}

def pack : Entry sz → Event (enlarged sz)
  | .read q w => .read q w
  | .issue m v a => .issue m (encode (sz := sz) (v,a))

theorem ticket (o : Message → Lookup) (es : History sz) :
    (es.map (annotate o)).map pack = es.map (record o) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  cases e <;> rfl

def replay (o : Message → Lookup) (f : Family (enlarged sz) Empty) : Family sz Empty where
  C := f.C
  fin := f.fin
  decode := f.decode
  enc := f.enc
  dec_enc := f.dec_enc
  Presc := f.Presc
  word := f.word
  ans es := f.ans (es.map (record o))
  Hit es := f.Hit (es.map (record o))
  free_law es := f.free_law (es.map (record o))
  presc_law es := f.presc_law (es.map (record o))

variable (fs : Fin m → Family (enlarged sz) Empty)

def families (o : Message → Lookup) : Fin m → Family sz Empty := fun i => replay o (fs i)

theorem free (o : Message → Lookup) (q : Query) :
    FreeGate (families fs o) q ↔ FreeGate fs q := Iff.rfl

def answer (es : List (Entry sz)) (q : Query) (w : BitVec 256) :=
  gateOther fs (fun _ => w) (es.map pack) q (fun _ => none)

def Clear : Prop := ∀ q, frame q ≠ none ∨ q = padding → gateAt fs q = none

theorem clean (h : Clear fs) (es : List (Entry sz)) (q : Query) (w : BitVec 256)
    (sp : frame q ≠ none ∨ q = padding) : answer fs es q w = some w := by
  unfold answer gateOther
  rw [h q sp]

variable (p : SitePlan sz)
def attach : SitePlan sz := {p with other := answer fs}

theorem other (H : DigTab) (o : Message → Lookup) :
    ((attach fs p).layer H o).other =
      gateOther (families fs o) ((attach fs p).sheet.background H) := by
  funext es q v
  have ev : v = fun _ => none := funext fun x => x.1.elim
  subst v
  change answer fs (es.map (annotate o)) q ((attach fs p).sheet.background H q) = _
  rw [answer, ticket]
  unfold gateOther
  cases e : gateAt fs q with
  | none =>
    have e' : gateAt (families fs o) q = none := e
    rw [e']
  | some s =>
    have e' : gateAt (families fs o) q = some s := e
    rw [e'] <;> rfl

theorem panel (h : Clear fs) (H : DigTab) (o : Message → Lookup) :
    (attach fs p).sheet.desk.panel.schemaAt H o = schema ((attach fs p).layer H o) :=
  (attach fs p).layer_eq (clean fs h) H o

open _root_.Alias29.Contest (Programs)

variable (H : DigTab) (o : Message → Lookup)

abbrev deep := (attach fs p).layer H o

/-- Use the same nominal set for every choice of openings. -/
theorem address_set :
    N0 (deep fs p H o) (N1 (families fs o)) = N0 p.base (N1 fs) := by
  apply Finset.ext
  intro q
  simp only [N0, Finset.mem_union, mem_Ndeep, mem_N1] <;> rfl

theorem coupled {n : ℕ} (t : Raw sz Bool) (sk : SecretKey) (d : Tp n) (T : Hash)
    (pg : Programs sz) (h : Clear fs) (gd : GateDisj (families fs o) p.base)
    (pr : Prescribed p.base T) (bf : BgForm (deep fs p H o) sk T)
    (tw : TableWord fs T)
    (bk : Background (families fs o) ((attach fs p).sheet.background H)
      (deep fs p H o) sk T) :
    let S := (attach fs p).sheet.desk.panel.schemaAt H o
    let Δ := deep fs p H o
    Coupled pg sk (destS S (N0 p.base (N1 fs)) t Desk.labels sk T d) (S.service d)
      t Desk.labels (InputEvent Δ Desk.labels t d (OtherEvent (families fs o) Δ Desk.labels t d)) n := by
  dsimp only
  rw [panel fs p h H o, ← address_set fs p H o]
  exact coupled_gate (families fs o) ((attach fs p).sheet.background H) (deep fs p H o)
    Desk.labels t sk d T pg (other fs p H o) gd pr bf tw bk

end
end Uniform2754.Compiler.Tape.ReaderService.Gated
