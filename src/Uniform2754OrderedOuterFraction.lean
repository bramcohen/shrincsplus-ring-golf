import Uniform2754OrderedOuterFund
import Uniform2754OrderedOuterOverlap
import Uniform2754OrderedPartialExpansion
import Alias29PinWord
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Outer
open Reentry.Partial
variable {I : Type} [DecidableEq I] {P : I → Path} {p : Fin 44} {g t : ℕ}

def fraction (D v : ℕ) : ℚ := (min D v : ℕ) / (D : ℚ)

theorem fraction_nn (D v : ℕ) : 0 ≤ fraction D v := by
  unfold fraction
  positivity

omit [DecidableEq I] in
theorem coversOne {D : ℕ} (pos : 0 < D) (S : Finset I) (v : I → ℕ)
    (paid : D ≤ ∑ i ∈ S, v i) : 1 ≤ ∑ i ∈ S, fraction D (v i) := by
  have cap : D ≤ ∑ i ∈ S, min D (v i) := by
    by_cases hit : ∃ i ∈ S, D ≤ v i
    · obtain ⟨i,mem,h⟩ := hit
      exact (min_eq_left h).symm.le.trans
        (single_le_sum (f:=fun j => min D (v j)) (fun _ _ => Nat.zero_le _) mem)
    push Not at hit
    exact paid.trans (sum_le_sum fun i hi => (min_eq_right (hit i hi).le).symm.le)
  unfold fraction
  rw [←sum_div,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast cap

def siteFee (J D r : ℕ) (y : ℤ) :=
  fraction D (Wave.amount 512 10 r y - 2^(9-J))

def outerFee (t J D : ℕ) (w a : Path) :=
  ∑ r ∈ range (J+1), ∑ y ∈ Icc (0 : ℤ) (size r/2),
    if markAt a w t r y then siteFee J D r y else 0

theorem outerNN (t J D : ℕ) (w a : Path) : 0 ≤ outerFee t J D w a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (fraction_nn _ _) le_rfl

theorem fee_ge {J v : ℕ} {w a : Path} (D : ℕ) (h : claimed t J w a v) :
    fraction D v ≤ outerFee t J D w a := by
  obtain ⟨r,l,y,m,_,b,rfl⟩ := h
  unfold outerFee
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
    ite_nonneg (fraction_nn _ _) le_rfl) (mem_range.mpr (Nat.lt_succ_of_le l)))
  refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg (fraction_nn _ _) le_rfl)
    (mem_Icc.mpr ⟨m.1,b⟩))
  rw [if_pos m]

omit [DecidableEq I] in
theorem fundedFee [Fintype I] {J q cert : ℕ} {w : Path}
    (h : funded t J q cert w P) (pos : 0 < Wave.threshold q cert (t+1) J) :
    1 ≤ ∑ i, outerFee t J (Wave.threshold q cert (t+1) J) w (P i) := by
  obtain ⟨S,v,paid,claims⟩ := h
  refine (coversOne pos S v paid).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => outerNN ..)))
  exact sum_le_sum fun i hi => fee_ge _ (claims i hi).2
#print axioms fundedFee
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
