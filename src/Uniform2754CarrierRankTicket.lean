import Uniform2754CarrierRankImage
import Uniform2754ChainRepairGridRead

/-! Each checked mask entry is the sum of the physical run charges,
before division by the fresh factorial. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.Transition (StatePrice)
open scoped Classical
noncomputable section
namespace Coins.Visits
variable {n : ℕ}

def runPrice (j : Fin 11) (A : Finset (Fin n)) (i : ℕ) (M : Set4) (r : Fin n → Run) :=
  avg (fun v => atom i M (final r).card (observed (some j) A v r)) * shares A r

theorem runPrice_nn (j : Fin 11) (A : Finset (Fin n)) (i : ℕ) (M : Set4)
    (r : Fin n → Run) : 0 ≤ runPrice j A i M r := by
  apply mul_nonneg _ (sharesNN A r)
  unfold avg
  exact div_nonneg (sum_nonneg fun _ _ => by unfold atom; split <;> norm_num)
    (Nat.cast_nonneg _)

theorem runPrice_sum (j : Fin 11) {A K : Finset (Fin n)} (h : K ⊆ A)
    (i : ℕ) (M : Set4) :
    (∑ r ∈ incomingRuns A K, runPrice j A i M r) =
      ticketPrice (some j) (atom i M) K.card (A.card-K.card) := by
  rw [ticketEq _ _ h]
  exact _root_.Uniform2754.CarrierRankImage.sum_average (incomingRuns A K)
    (fun r v => atom i M (final r).card (observed (some j) A v r)) (shares A)

theorem rankEntry {k d i : ℕ} {j : Fin 11} {W : StatePrice}
    (check : Checked (some j) k d W) (hi : i ≤ k+d) (M : Set4) :
    ticketPrice (some j) (atom i M) k d = W i M := by
  have eq : ticketPrice (some j) (atom i M) k d = dot (k+d) W (atom i M) := by
    apply testGrid
    intro l hl S
    rw [← check l hl S]
    exact exactColumn S j k d l
  rw [eq,dot,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp [atom]
  intro l _ ne
  simp [atom,Ne.symm ne]

#print axioms runPrice_sum
#print axioms rankEntry
end Coins.Visits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
