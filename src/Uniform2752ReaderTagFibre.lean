import ReaderReplica2752

/-! ReaderSharedTape, source calculation. At a fixed live tag, reindex
its full fibre by independent starts and option replicas plus arbitrary
unused choices. Only the tag frequency remains to be bounded. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {A B Ω U : Type} [Fintype Ω] [Nonempty Ω] [Fintype U] [Nonempty U]
    [DecidableEq A] [DecidableEq B]

private theorem replica_atom {p : ProbComp A} (r : Replica p) (a : A) :
    ENNReal.ofReal (umean r.I (fun i => if r.out i = a then 1 else 0) : ℝ) =
      Pr[= a | p] := by
  rw [← atom_mean]
  exact (r.mean (fun x => if x = a then 1 else 0) (fun _ => by split <;> simp)).symm

private theorem filter_product (P : Ω → Prop) [DecidablePred P] (f : Ω → ℚ) :
    umean Ω (fun i => if P i then f i else 0) =
      umean Ω (fun i => if P i then 1 else 0) * umean ↥(univ.filter P) (fun i => f i.val) := by
  unfold umean
  rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Fintype.card_coe,
    sum_coe_sort (univ.filter P) f]
  by_cases h : (univ.filter P).card = 0
  · simp [card_eq_zero.mp h]
  · have hp : ((univ.filter P).card : ℚ) ≠ 0 := by exact_mod_cast h
    field_simp

theorem tag_fibre {p : ProbComp A} {q : ProbComp B} (r : Replica p) (s : Replica q)
    (P : Ω → Prop) [DecidablePred P] (obs : Ω → A × B)
    (index : ↥(univ.filter P) ≃ (r.I × s.I) × U)
    (read : ∀ i, obs i.val = (r.out (index i).1.1,s.out (index i).1.2)) (a : A) (b : B) :
    ENNReal.ofReal (umean Ω (fun i => if P i ∧ obs i = (a,b) then 1 else 0) : ℝ) =
      ENNReal.ofReal (umean Ω (fun i => if P i then 1 else 0) : ℝ) *
        (Pr[= a | p] * Pr[= b | q]) := by
  let f := fun i : Ω => if obs i = (a,b) then (1 : ℚ) else 0
  let g := fun i : r.I => if r.out i = a then (1 : ℚ) else 0
  let h := fun i : s.I => if s.out i = b then (1 : ℚ) else 0
  have same : umean ↥(univ.filter P) (fun i => f i.val) = umean r.I g * umean s.I h := by
    rw [← umean_prod_mul, ← umean_prod_fst (A := r.I × s.I) (B := U), ← umean_equiv index]
    refine umean_congr fun i => ?_
    by_cases hr : r.out (index i).1.1 = a <;> simp [f, g, h, read, hr]
  have freq : 0 ≤ umean Ω (fun i => if P i then 1 else 0) :=
    umean_nonneg fun _ => by split <;> simp
  have pos : 0 ≤ umean r.I g := umean_nonneg fun _ => by unfold g; split <;> simp
  simp only [ite_and]
  rw [filter_product P f, same, Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr freq),
    Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr pos)]
  rw [← replica_atom r a, ← replica_atom s b]

end
end Uniform2752.Machine.Completion
