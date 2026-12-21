import Uniform2754ChainLateProofTraceProduct
import Uniform2754ChainLateProofTraceTests

/-! Charge the common rank tests once per refined history.
The remaining pointwise obligation involves only the lane costs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace StopCover
variable {n j : ℕ}

theorem testedBudget {I : Type} (k : Fin 3) (hn : 0 < n) (hj : j < 44) {p : Profile}
    (hp : p ∈ grid n) (S : Finset I) (project : I → Trace n j)
    (lane : I → Ticket → Fin n → Ticket → ℚ)
    (ln : ∀ t ∈ S, ∀ x i y, 0 ≤ lane t x i y)
    (stable : ∀ t ∈ S, stableLane k (lane t))
    (cover : ∀ x b z s, realizes k x b p z s →
      ∃ t ∈ S, project t = z ∧ affordable k x b j (finish z)
        (∏ i, lane t x i (b i))) :
    mass (book k hn hj) p ≤ Load.unitCap k *
      ∑ t ∈ S, avg (fun x => ∏ i, avg (lane t x i)) * probability (tests (project t)) := by
  refine groupedBudget k hn hj hp S project
    (fun t u => Masks.ind (tests (project t) u)) lane ?_ ln stable ?_
  · intro t _ u
    unfold Masks.ind
    split <;> simp
  · intro x b z s ok
    obtain ⟨t,mem,e,paid⟩ := cover x b z s ok
    refine ⟨t,mem,e,?_⟩
    rw [groupedPrice,e,Masks.ind,if_pos (realizedTests ok),mul_one]
    exact paid

#print axioms testedBudget
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
