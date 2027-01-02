import ReaderMeasureSeedFactory2752
import ReaderMeasureAtoms2752

/-! Use the actual measured copy exchange to compare live physical demand. -/
namespace Uniform2752.Reader.Prep.Measure.SeedFactory

open ShrincsGolf Alias29.Shortage Finset
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2752.Coupled (fillFree)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {a : Adversary signSub.sizes} {Q : ℕ}
    {input : Input legacy2752.sizes .sign} {coin : Draw} {V : Type}
    (f : SeedFactory a Q input coin V) (n : ℕ)

abbrev exchange := f.placement.routes.copies.perm n

theorem exchanged_record (b : f.direct.pad.book.space.Leaf n) :
    f.record (f.exchange n b).1.1 = f.record b.1.1 := by
  let v := fillFree (f.placement.routes.old b.1) b.2.1
  change f.record ⟨b.1.1.1, b.1.1.2.1, f.writtenOrdinary b.1 v⟩ = f.record b.1.1
  refine (f.record_eq b.1.1 (f.writtenOrdinary b.1 v) ?_).symm
  intro d keep
  have no : (f.placement.routes.link b.1).send (.inl d) = none :=
    f.protects (f.direct.drop b.1) d keep
  exact ((f.placement.routes.link b.1).untouched (f.direct.pad.words b.1) v no).symm

theorem exchanged_table_iff {D : Finset Query} (b : f.direct.pad.book.space.Leaf n) (y : D → Ans) :
    let z := f.exchange n b
    (fun q : D => f.direct.pad.book.table n z q.val) = y ↔
      (∀ q : D, q.val ∈ f.direct.pad.book.space.cells z.1 →
        f.placement.routes.old b.1 q.val = y q) ∧
      outsideAgrees (f.direct.pad.book.space.cells z.1) (f.direct.pad.book.outside z.1) y := by
  intro z
  have eval (q : D) : f.direct.pad.book.table n z q.val =
      if q.val ∈ f.direct.pad.book.space.cells z.1 then f.placement.routes.old b.1 q.val
      else f.direct.pad.book.outside z.1 q.val := by
    by_cases h : q.val ∈ f.direct.pad.book.space.cells z.1
    · rw [Book.table, fillFree, dif_pos h, if_pos h] <;> rfl
    · rw [Book.table, fillFree, dif_neg h, if_neg h]
  constructor
  · intro h
    exact ⟨fun q hq => (if_pos hq).symm.trans ((eval q).symm.trans (congrFun h q)),
      fun q hq => (if_neg hq).symm.trans ((eval q).symm.trans (congrFun h q))⟩
  · rintro ⟨free, outside⟩
    funext q
    rw [eval]
    by_cases h : q.val ∈ f.direct.pad.book.space.cells z.1
    · exact (if_pos h).trans (free q h)
    · exact (if_neg h).trans (outside q h)

theorem live_readback_bound {D : Finset Query} {K : Type}
    (live : f.direct.pad.book.space.Leaf n → Prop)
    (label : f.direct.pad.book.space.Leaf n → K)
    (src : f.direct.pad.book.space.Leaf n → D → Ans)
    (stableLabel : ∀ b, label (f.exchange n b) = label b)
    (readback : ∀ b, live (f.exchange n b) →
      (fun q : D => f.direct.pad.book.table n (f.exchange n b) q.val) = src b)
    (k : K) (y : D → Ans) :
    (∑ b : f.direct.pad.book.space.Leaf n,
      if live b ∧ label b = k ∧ (fun q : D => f.direct.pad.book.table n b q.val) = y
        then f.direct.pad.book.space.wt n b else 0) ≤
      ∑ b : f.direct.pad.book.space.Leaf n,
        if label b = k ∧ src b = y then f.direct.pad.book.space.wt n b else 0 := by
  rw [← Equiv.sum_comp (f.exchange n)]
  refine sum_le_sum fun b _ => ?_
  have w := f.placement.routes.copies.stable n b
  by_cases on : live (f.exchange n b)
  · rw [readback b on, stableLabel b]
    simp [on, w]
  · simp only [on, false_and, if_false]
    split
    · exact ((f.direct.pad.book.space.draw n).pos b).le
    · exact le_rfl

#print axioms exchanged_record
#print axioms exchanged_table_iff
#print axioms live_readback_bound

end
end Uniform2752.Reader.Prep.Measure.SeedFactory
