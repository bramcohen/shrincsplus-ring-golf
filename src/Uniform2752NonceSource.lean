import Uniform2752NonceEarliest
import Uniform2752NoncePhysical

/-! Select a source on the projection used by physicalIssue. See NonceRun2752.md. -/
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
open _root_.Alias29.Contest (extend)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
variable {Z B : Type} {D : Finset Query}

def clearIssue (trial : Z → Trial K) (p : P) (y : Z) :=
  (trial y).Clear ∧ ∃ j, (trial y).First j p

theorem clearIssued (trial : Z → Trial K) (y : Z) (e : (trial y).I) :
    ∃ p, clearIssue trial p y := e

variable (base : Z → B) (table : Z → Tab D)
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (compute : ∀ p, B → (DeepDomain D → BitVec 256) → Zeros p)
    (trial : Z → Trial K)

def keptProjection (p : P) (z : Z) :=
  retain (quarter_book hb) p (deepAtPlace p (compute p)) (base z) (table z)

theorem sourceVisit
    (hash : ∀ y, (trial y).h = extend D ∅ (table y))
    (common : ∀ p y z, keptProjection base table hb compute p y = keptProjection base table hb compute p z →
      (trial y).sk = (trial z).sk ∧ (trial y).tree = (trial z).tree ∧ (trial y).N = (trial z).N)
    (pay : ∀ y j p, (trial y).Clear → (trial y).First j p →
      PaySupport (trial y) p (deepAtPlace p (compute p) (base y) (table y)) j)
    {p : P} {z : Z}
    (mark : marked (keptProjection base table hb compute) (clearIssue trial) p
      (keptProjection base table hb compute p z)) :
    ∃ a : VisitWitness (trial z) D B p, a.stop < (trial z).N ∧
      ∃ y j, a.old = trial y ∧ base y = base z ∧ a.stop ≤ j ∧ a.old.First j p ∧
        a.pair.zeros = deepAtPlace p (compute p) (base y) (table y) := by
  obtain ⟨y,⟨clear,j,first⟩,eq⟩ := mark
  have same : base y = base z := congrArg Prod.fst eq
  obtain ⟨seed,tree,len⟩ := common p y z eq
  let r : Fibre B p (table y) (table z) :=
    ⟨hb,deepAtPlace p (compute p),base y,base z,eq⟩
  have zeros : r.zeros = deepAtPlace p (compute p) (base y) (table y) :=
    compute_deep (compute p (base y)) (table y)
  have support := pay y j p clear first
  rw [← zeros] at support
  obtain ⟨a,old,le,atJ,cells⟩ :=
    earliest (trial y) (trial z) r (hash y) (hash z) seed tree clear first support
  exact ⟨a,lt_of_le_of_lt le (len ▸ first.1),y,j,old,same,le,atJ,cells.trans zeros⟩

#print axioms clearIssued
#print axioms sourceVisit
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
