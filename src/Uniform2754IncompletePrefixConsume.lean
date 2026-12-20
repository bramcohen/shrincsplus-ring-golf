import Uniform2754IncompletePrefixFiber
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

open OrbitLimits
namespace Stem
variable {p : Fin q → Spot → ℚ}

theorem consume (nn : ∀ i z, 0 ≤ p i z) (a : Fin q) (T : Finset (Fin q)) (s : Finset Spot) :
    restrictedBill p T s ≤ restrictedBill p (T.erase a) s +
      ∑ z ∈ s, p a z * restrictedBill p (T.erase a) (s.erase z) := by
  let A := choices T s
  let free := fun b : ↥s ↪ Fin q => ∀ z, b z ≠ a
  have no : A.filter free = choices (T.erase a) s := by
    ext b
    simp only [A,free,choices,mem_filter,mem_univ,true_and,mem_erase]
    exact ⟨fun h z => ⟨h.2 z,h.1 z⟩,fun h => ⟨fun z => (h z).2,fun z => (h z).1⟩⟩
  have fixed := sum_le_sum (s:=univ) fun z (_ : z ∈ (univ : Finset ↥s)) => fixedFee nn z a T
  rw [←sum_attach s]
  refine le_trans ?_ (add_le_add le_rfl fixed)
  change ∑ b ∈ A, fee p b ≤ (∑ b ∈ choices (T.erase a) s, fee p b) + _
  rw [←no,sum_filter]
  simp only [sum_filter]
  rw [sum_comm,←sum_add_distrib]
  apply sum_le_sum
  intro b _
  have pos : 0 ≤ fee p b := prod_nonneg fun _ _ => nn _ _
  have nz (z : ↥s) : 0 ≤ (if b z = a then fee p b else 0) := by split <;> first | exact pos | exact le_rfl
  by_cases h : free b
  · rw [if_pos h]
    exact le_add_of_nonneg_right (sum_nonneg fun z _ => nz z)
  rw [if_neg h,zero_add]
  obtain ⟨z,e⟩ := not_forall.mp h
  have hit := not_not.mp e
  exact le_trans (by rw [if_pos hit]) (single_le_sum (s:=univ) (fun z _ => nz z) (mem_univ z))

#print axioms consume
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
