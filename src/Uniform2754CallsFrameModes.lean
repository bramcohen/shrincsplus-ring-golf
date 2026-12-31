import Uniform2754CallsWidth
import Uniform2754FailureStage
import Uniform2754CallsDraw

namespace Uniform2754.Calls.Digest
open Alias29 (S0 S1 S2 S3 rawMass multiplicity)
open Alias29.U2754.Digest (Place X)
open Alt131 (npos)
open Uniform2754.Signing (acceptance wt numer)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

inductive Mode where
  | skip
  | fresh (w : Width)
  | old
  deriving DecidableEq

theorem width_mass (w : Width) :
    mass (fun s => width s = w) = npos (Retry.widthIndex w) * numer (Retry.widthIndex w) := by
  let f (m : ℕ) := if tier m = w then m else 0
  have e : mass (fun s => width s = w) =
      512 * (512 * ∑ y : Fin 412, ∑ x : Fin 992, f (multiplicity x y)) := by
    have c : mass (fun s => width s = w) = ∑ s : Place, f (rawMass s) := by
      refine sum_congr rfl fun s _ => ?_
      by_cases h : tier (rawMass s) = w <;> simp [f,width,h]
    rw [c]
    simp only [Place,S0,S1,S2,S3,rawMass,Fintype.sum_prod_type_right,
      sum_const,card_univ,smul_eq_mul,X,Fintype.card_fin,← mul_sum]
  rw [e,Alias29.rectangle_sum]
  unfold f
  cases w <;> decide +kernel

#print axioms width_mass
end
end Uniform2754.Calls.Digest
