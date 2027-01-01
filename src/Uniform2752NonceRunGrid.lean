import Uniform2752NonceSource
import Uniform2752NonceDrawCharge
import Uniform2752NonceClassify

/-! Choose the visits from retained projections and sum them. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open _root_.Alias29.Contest (extend)
variable {Ω : Type} {N : ℕ} {D : Finset Query}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (i j : Half)
set_option exponentiation.threshold 2000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
variable {C : Type} (base : Ω × Half × Half → C) (table : Ω × Half × Half → Tab D)
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (compute : ∀ p, C → (DeepDomain D → BitVec 256) → Zeros p)
    (trial : Ω × Half × Half → Trial K)

def AtSource (z : Ω × Half × Half) {p : P} (a : VisitWitness (trial z) D C p) : Prop :=
  a.stop < (trial z).N ∧ ∃ y j, a.old = trial y ∧ base y = base z ∧ a.stop ≤ j ∧
    a.old.First j p ∧ a.pair.zeros = deepAtPlace p (compute p) (base y) (table y)

abbrev GridMarks (z : Ω × Half × Half) :=
  Marks (keptProjection base table hb compute) (clearIssue trial) z

structure RunGrid where
  hash : ∀ y, (trial y).h = extend D ∅ (table y)
  common : ∀ p y z, keptProjection base table hb compute p y = keptProjection base table hb compute p z →
    (trial y).sk = (trial z).sk ∧ (trial y).tree = (trial z).tree ∧ (trial y).N = (trial z).N
  pay : ∀ y j p, (trial y).Clear → (trial y).First j p →
    PaySupport (trial y) p (deepAtPlace p (compute p) (base y) (table y)) j
  gate : ∀ z p (a : VisitWitness (trial z) D C p),
    AtSource base table compute trial z a → QuarterGate a V
  grid : ∀ (z : Ω × Half × Half) (u : B.usable z.1), OnDraw (trial z) B ⟨z.1,u⟩ z.2.1 z.2.2
  loc : Query → P
  facts : ∀ (z : Ω × Half × Half) (u : B.usable z.1)
    (h : ∀ p : GridMarks base table hb compute trial z, VisitWitness (trial z) D C p.val),
    (∀ p, AtSource base table compute trial z (h p)) →
    LocalFacts (trial z) Subtype.val h (B.gate ⟨z.1,u⟩ z.2.1 z.2.2).M
      (B.gate ⟨z.1,u⟩ z.2.1 z.2.2).hid loc

variable (r : RunGrid B base table hb compute trial)

def runCopy (z : Ω × Half × Half) :
    CopyData B (keptProjection base table hb compute) (clearIssue trial) C z := by
  have ex : ∀ p : GridMarks base table hb compute trial z,
      ∃ a : VisitWitness (trial z) D C p.val, AtSource base table compute trial z a :=
    fun p => sourceVisit base table hb compute trial r.hash r.common r.pay
      (p := p.val) (z := z) p.property
  let h := fun p => (ex p).choose
  have src : ∀ p, AtSource base table compute trial z (h p) := fun p => (ex p).choose_spec
  let gates := fun p => r.gate z _ (h p) (src p)
  refine ⟨trial z,h,gates,r.grid z,r.loc,?_⟩
  intro u
  refine classified (trial z) Subtype.val h gates Subtype.val_injective
    (fun p => (src p).1) ?_ (r.facts z u h src)
  intro p
  obtain ⟨_,j,_,_,le,first,_⟩ := (src p).2
  exact ⟨j,le,first⟩

include r in
theorem runCharge [Fintype Ω] (ε : ℚ)
    (size : (Fintype.card {o // ¬ B.usable o} : ℚ) = ε * Fintype.card Ω) :
    let π := keptProjection base table hb compute
    119808 * (∑ o, ∑ a, ∑ s, places π (marked π (clearIssue trial)) o a s) ≤
      (∑ o, ∑ a, ∑ s, drawStars B o a s) + 119808 * (∑ o, ∑ a, ∑ s, drawMids B o a s) +
      3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) :=
  drawCharge B _ _ (runCopy B base table hb compute trial r) ε size

#print axioms runCopy
#print axioms runCharge
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
