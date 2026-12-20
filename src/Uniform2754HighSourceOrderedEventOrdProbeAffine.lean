import Uniform2754HighSourceOrderedEventOrdProbeKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Phase) (S : Res)

/-- The two evaluations used to construct the away and companion
coefficients determine each single-helper polynomial. -/
theorem probe_affine (z : ℚ) (n : ℕ) (c : Bool) :
    probeValue k a pat p S z n c = probeValue k a pat p S 0 n c +
      z*(probeValue k a pat p S 1 n c - probeValue k a pat p S 0 n c) := by
  induction n generalizing c with
  | zero => cases c <;> simp [probeValue]
  | succ n ih =>
    cases c <;> simp only [probeValue,ih,Bool.false_eq_true,ite_false,ite_true] <;> ring

def coeff (n : ℕ) (c b : Bool) : ℚ :=
  if b then probeValue k a pat p S 1 n c - probeValue k a pat p S 0 n c
  else probeValue k a pat p S 0 n c

theorem coeff_eq (z : ℚ) (n : ℕ) (c : Bool) :
    probeValue k a pat p S z n c =
      coeff k a pat p S n c false + z * coeff k a pat p S n c true :=
  probe_affine k a pat p S z n c

#print axioms coeff_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
