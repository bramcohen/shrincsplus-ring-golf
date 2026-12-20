import Uniform2754IncompletePrefixPattern
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
structure Outline where
  start : ℤ
  split : ℕ
  pattern : Uniform2754.HighSource.Pattern

def outline (u : Plan) : Outline := ⟨u.start,u.split,u.pattern⟩

theorem uniqueFrame {S : Finset Plan} {o : Outline} (same : ∀ u ∈ S, outline u = o) :
    Set.InjOn Plan.first (↑S : Set Plan) := by
  intro u hu v hv eq
  have fields := (same u hu).trans (same v hv).symm
  cases u
  cases v
  simp only [outline,Outline.mk.injEq] at fields
  rw [Plan.mk.injEq]
  exact ⟨eq,fields⟩

#print axioms uniqueFrame
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
