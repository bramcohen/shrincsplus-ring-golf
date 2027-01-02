import ReaderMeasureMask2752
import Uniform2752NoncePrefixMask

/-! Installed acceptance as four row tests. See ReaderInstalledMaskTests2752.md. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage (Ans)
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.Census (keep)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory (acceptedAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000
attribute [local irreducible] layoutDeep _root_.Alias29.U2754.Images.Bank.book

variable {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D)

def ownerExitAt (p : P) (Y : D → Ans) : Prop :=
  C.ownerExitOne p ((Uo₀ hb C).t p Y).2 (fun j => Y ((layoutDeep D).leaf.block p j))

theorem owner_failed_iff (p : P) (Y : D → Ans) :
    (Uo₀ hb C).W p Y ↔ ¬ ownerExitAt hb C p Y := by
  change ¬(p = p ∧ ownerExitAt hb C p Y) ↔ _
  simp only [true_and, eq_self]

theorem acceptedAt_decisions (p : P) (Y : D → Ans) :
    acceptedAt (decisions hb C Y) p ↔
      ¬(Ut₀ hb C).W p.2.2.2 Y ∧ ¬(Us₀ hb C).W p.2.2 Y ∧
      ¬(Ub₀ hb C).W p.2 Y ∧ ownerExitAt hb C p Y := by
  simp only [acceptedAt, keep, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [decisions, mem_leafField]
  simp only [wfull, mem_field_top, mem_field_suffix, mem_field_branch, owner_failed_iff]
  tauto

theorem rejectedAt_decisions (p : P) (Y : D → Ans) :
    ¬ acceptedAt (decisions hb C Y) p ↔
      (Ut₀ hb C).W p.2.2.2 Y ∨ (Us₀ hb C).W p.2.2 Y ∨
      (Ub₀ hb C).W p.2 Y ∨ ¬ ownerExitAt hb C p Y := by
  rw [acceptedAt_decisions]
  tauto

#print axioms owner_failed_iff
#print axioms acceptedAt_decisions
#print axioms rejectedAt_decisions
end
end Uniform2752.Reuse.Mask.LogRows

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf Uniform2752.Reader.PM
open CappedWriter (Trial size)
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry saltAt)
open _root_.Uniform2752.Reuse.Mask.LogRows
open BankHistory (acceptedAt picked Earlier)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

namespace ReturnChoice.Source
theorem prefixTests_of_rows {V : Type} {D : Finset Query} {s : Source V}
    {w : Trial Empty} {m : Message} {y : Signature size} {i : ℕ}
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D) (Y : D → Ans)
    (hi : i < 2^25) (salt : Signer.IssueWire.wire.salt y = saltAt (tailEntry w.sk m) w.h i)
    (hit : picked w m s.pair i = some (w.place m y)) (past : Earlier w m s.pair i)
    (win : let p := w.place m y
      ¬(Ut₀ hb C).W p.2.2.2 Y ∧ ¬(Us₀ hb C).W p.2.2 Y ∧
        ¬(Ub₀ hb C).W p.2 Y ∧ ownerExitAt hb C p Y)
    (early : ∀ k < i, ∀ p, picked w m s.pair k = some p →
      (Ut₀ hb C).W p.2.2.2 Y ∨ (Us₀ hb C).W p.2.2 Y ∨
        (Ub₀ hb C).W p.2 Y ∨ ¬ ownerExitAt hb C p Y) :
    s.PrefixTests w m y (acceptedAt (decisions hb C Y)) := by
  refine ⟨i,hi,salt,hit,past,(acceptedAt_decisions hb C _ Y).mpr win,?_⟩
  intro k hk p select
  exact (rejectedAt_decisions hb C p Y).mpr (early k hk p select)

#print axioms prefixTests_of_rows
end ReturnChoice.Source
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
