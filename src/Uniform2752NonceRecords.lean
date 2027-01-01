import Uniform2752NonceGate
import LocalRecordCuts2752

/-! Replay at the retained addresses suffices for every test that
depends on the resulting local record. No suffix tape is retained. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
attribute [local irreducible] Bank.book

structure RecordRun (D : Finset Query) (B S : Type) (p : P) where
  hb : Bank.book ⊆ D
  deep : B → Tab D → Zeros p
  b : B
  c : B
  old : Tab D
  newTable : Tab D
  same : retain (quarter_book hb) p deep b old =
    retain (quarter_book hb) p deep c newTable
  advance : Tab D → S → S
  reads : S → ↥D → Prop
  locality : ∀ f g s, (∀ q, reads s q → f q = g q) → advance f s = advance g s
  left : ℕ → S
  right : ℕ → S
  len : ℕ
  init : left 0 = right 0
  oldStep : ∀ i < len, left (i+1) = advance old (left i)
  newStep : ∀ i < len, right (i+1) = advance newTable (right i)
  misses : ∀ i < len, ∀ q, reads (left i) q →
    ¬ ∃ j, tupleCells (quarter_book hb) p (deep b (mask old)) j = q

theorem RecordRun.agree {D : Finset Query} {B S : Type} {p : P}
    (r : RecordRun D B S p) : ∀ i ≤ r.len, r.left i = r.right i :=
  _root_.Alias29.U2752.LocalRecord.replay r.advance r.reads r.locality
    r.old r.newTable r.left r.right r.init r.len r.oldStep r.newStep
    (fun i hi q hq => outside r.hb p r.deep r.same q (r.misses i hi q hq))

/-- Build the two event predicates before testing whether a hit occurred.
The test can include the common public history at each index. -/
structure RecordTests (p : P) where
  D : Finset Query
  B : Type
  S : Type
  run : RecordRun D B S p
  test : ℕ → S → Prop

def RecordTests.before {p : P} (r : RecordTests p) (u : ℕ) :=
  r.test u (r.run.left r.run.len)

def RecordTests.after {p : P} (r : RecordTests p) (u : ℕ) :=
  r.test u (r.run.right r.run.len)

theorem RecordTests.same {p : P} (r : RecordTests p) : r.before = r.after := by
  funext u
  unfold before after
  rw [r.run.agree r.run.len le_rfl]

#print axioms RecordRun.agree
#print axioms RecordTests.same
end
end Uniform2752.Reader.PM

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
set_option autoImplicit false

theorem localRecordRecovery {M : Type} {N : ℕ} (s : ServiceData M N) (place : M → P)
    (records : ∀ p, RecordTests (place p))
    (clear : ∀ p u, u < (s.atSign p).val → s.agree p u → s.fresh p u →
      ¬ (records p).before u)
    (classify : ∀ p u, u < (s.atSign p).val → s.agree p u → s.fresh p u →
      s.input p u → s.hit p u ∨ (records p).after u) :
    ∀ p u, u < (s.atSign p).val → s.agree p u → s.fresh p u → s.input p u → s.hit p u := by
  intro p u lt eq ask event
  have h := classify p u lt eq ask event
  rw [← (records p).same] at h
  exact h.resolve_right (clear p u lt eq ask)

#print axioms localRecordRecovery
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
