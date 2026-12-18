import RootAssembleLift
import RootFitsModel
import RootFitsLayout
namespace Short2755.Primary.RootGame.Assemble
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

-- Draw a key, sample its live positions, draw payloads at those positions,
-- then include any remaining randomness with a history-dependent law.
abbrev State (K I : Type) := (K × Sample P) × I
variable {I K : Type} [Fintype I] [Fintype K]
def observed (ν : Law K) (bad : K → Bad) : P → State K I → ℚ :=
  pull (score (layout ν bad)) Prod.fst

structure Replay (ν : Law K) (bad : K → Bad) (κ : K × Sample P → Law I)
    {q : ℕ} (a : Trial (State K I) q) (p : ℚ) (w : Row) (z : ℚ)
    (other b : State K I → ℚ) : Prop where
  experiment : a.tape.toLaw = extend (model (layout ν bad) w) κ
  rest : Remaining a p w z (observed ν bad) other b

theorem Replay.items {ν : Law K} {bad : K → Bad} {κ : K × Sample P → Law I}
    {q : ℕ} {a : Trial (State K I) q} {p z : ℚ} {w : Row} {other b : State K I → ℚ}
    (h : Replay ν bad κ a p w z other b)
    (cnt : Counts (model (layout ν bad) w) w (score (layout ν bad))) :
    Inputs (layout ν bad) a p w z (observed ν bad) other b := by
  have pr : projects a.tape.toLaw (model (layout ν bad) w) Prod.fst := by
    rw [h.experiment]
    exact fst _ _
  exact supply pr (nonnegative _) cnt (clipped _ _) (raw _ _) h.rest

#print axioms Replay.items
end
end Short2755.Primary.RootGame.Assemble
