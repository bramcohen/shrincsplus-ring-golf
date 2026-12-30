import TrioJointEvent
import TrioMate
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)
open Shared RootIndividual
namespace Window
open Trio.Joint (wire Wire encode offset)
variable {I X : Type} [DecidableEq I] [Fintype I] [Fintype X] [Nonempty X]
theorem redraw (j : I) (f : (I → X) → ℚ) :
    umean (I → X) f = umean (I → X) (fun x => umean X (fun a => f (Function.update x j a))) := by
  let swap (z : (I → X) × X) := (Function.update z.1 j z.2,z.1 j)
  have inv : Function.Involutive swap := by
    rintro ⟨x,a⟩
    simp [swap]
  have h := umean_equiv (show (I → X) × X ≃ (I → X) × X from ⟨swap,swap,inv,inv⟩)
    (fun z => f z.1)
  rw [umean_prod_fst,umean_prod] at h
  exact h.symm

variable {E : Type} (S : Finset E) (F : E → (I → X) → ℚ) (labels : E → Finset I)
    (r b : E → ℚ)
    (active : ∀ e ∈ S, (labels e).Nonempty)
    (rangeF : ∀ e ∈ S, ∀ x, 0 ≤ F e x ∧ F e x ≤ b e)
    (stable : ∀ e ∈ S, ∀ j, j ∉ labels e → ∀ x a, F e (Function.update x j a)=F e x)
    (rate : ∀ e ∈ S, ∀ j ∈ labels e, ∀ x, umean X (fun a => F e (Function.update x j a)) ≤ r e)
include active rangeF stable rate
theorem edgeMoment (base : ℚ) (hb : 0 ≤ base) :
    umean (I → X) (fun x => (base + ∑ e ∈ S, F e x)^2) ≤
    (base + ∑ e ∈ S, r e)^2 + ∑ e ∈ S, r e * ∑ f ∈ S, if labels f = labels e then b f else 0 := by
  have avg (e) (he : e ∈ S) : umean (I → X) (F e) ≤ r e := by
    obtain ⟨j,hj⟩ := active e he
    rw [redraw j]
    exact (umean_mono (rate e he j hj)).trans (umean_const _ _).le
  have rn (e) (he : e ∈ S) : 0 ≤ r e :=
    (umean_nonneg fun x => (rangeF e he x).1).trans (avg e he)
  have lone (e f) (he : e ∈ S) (hf : f ∈ S) (j) (hj : j ∈ labels e) (hn : j ∉ labels f) :
      umean (I → X) (fun x => F e x * F f x) ≤ r e * r f := by
    rw [redraw j]
    simp_rw [stable f hf j hn,umean_mul_right]
    apply le_trans _ (mul_le_mul_of_nonneg_left (avg f hf) (rn e he))
    rw [←umean_mul_left]
    exact umean_mono fun x => mul_le_mul_of_nonneg_right (rate e he j hj x) (rangeF f hf x).1
  have pair (e f) (he : e ∈ S) (hf : f ∈ S) :
      umean (I → X) (fun x => F e x * F f x) ≤ r e*r f +
        r e*(if labels f = labels e then b f else 0) := by
    split
    · have bn := (rangeF f hf (Classical.arbitrary _)).1.trans (rangeF f hf _).2
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (rn e he) (rn f hf)))
      apply le_trans _ (mul_le_mul_of_nonneg_right (avg e he) bn)
      rw [←umean_mul_right]
      exact umean_mono fun x => mul_le_mul_of_nonneg_left (rangeF f hf x).2 (rangeF e he x).1
    · rename_i h
      rw [mul_zero,add_zero]
      by_cases p : labels e ⊆ labels f
      · obtain ⟨j,hj,hn⟩ := not_subset.mp (show ¬ labels f ⊆ labels e from fun h' => h (Subset.antisymm h' p))
        simp_rw [mul_comm (F e _)]
        rw [mul_comm (r e)]
        exact lone f e hf he j hj hn
      obtain ⟨j,hj,hn⟩ := not_subset.mp p
      exact lone e f he hf j hj hn
  have tot : umean (I → X) (fun x => ∑ e ∈ S, F e x) ≤ ∑ e ∈ S, r e := by
    rw [umean_sum]
    exact sum_le_sum avg
  have sq : umean (I → X) (fun x => (∑ e ∈ S, F e x)^2) ≤
      (∑ e ∈ S, r e)^2 + ∑ e ∈ S, r e * ∑ f ∈ S, if labels f = labels e then b f else 0 := by
    simp only [pow_two,sum_mul,mul_sum,umean_sum,←sum_add_distrib]
    exact sum_le_sum fun e he => sum_le_sum fun f hf => by
      simpa only [mul_comm (F e _) (F f _),mul_comm (r e) (r f)] using pair e f he hf
  simp only [add_sq,umean_add,umean_const,umean_mul_left]
  linarith only [sq,mul_le_mul_of_nonneg_left tot hb]
#print axioms edgeMoment
end Window
end
end Short2755.Primary.TrioCross
