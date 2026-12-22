import Uniform2754IncompleteD1MoveFor

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 280000
set_option Elab.async false
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}
variable (e : Frame.Exposure k t u) (z : TurnCase n) (price : Price) (q : Tariff n j)
variable (d : Fin n → ℕ) (V : Frame n j → Prop)

theorem allLeaves (each : ∀ c, childCover t V (requirement e z q c)
    (leafCost e z price c (moveFor e z d c) d)) :
    leaves e z price q d V := by
  refine ⟨fun _ => ?_,?_,?_⟩
  · refine (each .idle).weaken (fun _ _ _ h => h) ?_
    intro f _
    simp only [leafCost,pinRate,released,mul_one,one_mul,moveFor,actionValue,target,multiplier,updated]
    exact le_rfl
  · intro _ a _ i hi visit far
    have eq : laneFlag e d i = a := (candidate_iff.mp hi).2
    refine (each (.single i visit far)).weaken (fun _ _ _ h => h) ?_
    intro f _
    cases far <;> simp only [leafCost,pinRate,released,moveFor,eq,directShare,rate,GoalSite.distance,if_true,Bool.false_eq_true,if_false] <;> exact le_rfl
  intro _ _ a b _ _ i hi o ho
  have l : laneFlag e d i = a := (candidate_iff.mp hi).2
  have r : laneFlag e d o = b := (candidate_iff.mp (mem_erase.mp ho).2).2
  refine (each (.pair i o)).weaken (fun _ _ _ h => h) ?_
  intro f _
  simp only [leafCost,pinRate,released,moveFor,l,r,mul_one,doubleCharge,rate,GoalSite.distance]
  exact le_rfl

#print axioms allLeaves
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
