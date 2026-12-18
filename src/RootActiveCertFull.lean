import RootActiveCertTail
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootPrice
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
theorem swap {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    umean A (fun a => umean B (f a)) = umean B (fun b => umean A (fun a => f a b)) := by
  unfold umean
  rw [←sum_div,←sum_div,sum_comm,div_right_comm]

variable (i : Fin 31)
def size := scale * ((slot (layer i) : ℚ)/Zm)
theorem positive : 0 ≤ size i := by unfold size; have := scale_pos; positivity

theorem front (b : Tape i) :
    umean (split i).A (fun a => obs i ((split i).unpack.symm (b,a))) ≤
    umean Front (fun p => size i * Cert.exactMean (Terminal.count i b (home i p))) := by
  have e (a : (split i).A) : obs i ((split i).unpack.symm (b,a)) =
      ∑ j, fundsAt (split i) b j a := (partition i _).symm
  simp_rw [e,umean_sum,Cert.ownerFirst,preMass,←umean_mul_right]
  rw [←umean_sum]
  apply umean_mono
  intro p
  have single (j : Fin 512) : preScore i b j p =
      if home i p = j then if pre i b p then size i else 0 else 0 := by
    unfold preScore size
    by_cases h : home i p = j <;> simp [h]
  simp only [single,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  split
  · exact le_rfl
  · unfold Cert.exactMean
    exact mul_nonneg (positive i) (by positivity)

theorem bound : umean (Hist i) (obs i) ≤ size i * ceiling (load i) := by
  rw [← Terminal.average (split i).unpack.symm,umean_prod]
  apply (umean_mono (front i)).trans
  rw [swap (fun b p => size i * Cert.exactMean (Terminal.count i b (home i p)))]
  rw [←umean_const Front (size i * ceiling (load i))]
  apply umean_mono
  intro p
  rw [umean_mul_left]
  exact mul_le_mul_of_nonneg_left (occupancy i (home i p)) (positive i)

theorem clipped : umean (Hist i) (fun H => price (obs i H)) ≤ umean (Hist i) (obs i) := by
  apply umean_mono
  intro H
  have h : 0 ≤ obs i H := umean_nonneg (RootPrice.nn _ _)
  simpa using optimal h

#print axioms bound
#print axioms clipped
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
