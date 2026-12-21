import Uniform2754IncompleteSideFlagRun

namespace Uniform2754.SideEval.Wide.Four.Spec

/-- Numerical statement used by the geometric proof, with both replay vectors hidden. -/
structure Evidence (s : Spec) (v : ℕ) : Prop where
  valid : s.Valid
  lo : 1 ≤ s.L
  hi : s.L ≤ 1024
  last : s.last = 2048-s.L
  runs : ∃ (R : Run s (s.L-1)) (T : Run s s.L), R.total T = v

#print axioms Evidence
end Uniform2754.SideEval.Wide.Four.Spec
