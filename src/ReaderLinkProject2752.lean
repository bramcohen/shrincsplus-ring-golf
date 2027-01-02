import ReaderLinkScan2752
import ReaderLinkMarginal2752

/-! ReaderLinkProject2752. -/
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

open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.PM
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind class_cell upperTag)
variable {D F : Finset Query}
namespace TableScan
variable (sub : F ⊆ D) (m : Tab D) (A : TableScan D N)

def pull (v : Option (Cells D)) : Option (Cells F) :=
  if h : ∃ c, v = some (treeCells sub c) then some h.choose else none

theorem pull_iff (v : Option (Cells D)) (c : Cells F) :
    pull sub v = some c ↔ v = some (treeCells sub c) := by
  unfold pull
  split
  · rename_i h
    constructor
    · intro eq
      exact h.choose_spec.trans (congrArg (fun k => some (treeCells sub k)) (Option.some.inj eq))
    · intro eq
      exact congrArg some ((treeCells sub).injective (Option.some.inj (h.choose_spec.symm.trans eq)))
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨c,e⟩)

def project : TableScan F N where
  ask x i := pull sub (A.ask (replaceAt (treeCells sub) m x) i)
  stable := by
    intro x y i same
    refine congrArg (pull sub) (A.stable _ _ _ ?_)
    intro j hj q hq
    by_cases h : ∃ c, treeCells sub c = q
    · obtain ⟨c,rfl⟩ := h
      rw [at_entry, at_entry]
      exact same j hj c ((pull_iff sub _ c).mpr hq)
    · simp only [replaceAt,dif_neg h]

theorem projected_first (f : Tab D) (restore : replaceAt (treeCells sub) m
    (f ∘ treeCells sub) = f) (i : Fin N) (q : Cells F) :
    (project sub m A).trace.ask (f ∘ treeCells sub) i = some q ↔
      A.trace.ask f i = some (treeCells sub q) := by
  change (project sub m A).first _ _ = _ ↔ A.first _ _ = _
  rw [first_iff, first_iff]
  simp only [project,restore,pull_iff]

#print axioms pull_iff
#print axioms project
#print axioms projected_first
end TableScan
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
