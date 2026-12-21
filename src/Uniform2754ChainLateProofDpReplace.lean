import Uniform2754ChainLateProofDpBox
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)

theorem box_replace (i : Fin n) (H : Ticket → Prop) (d r : ℚ)
    (h : probability H / d ≤ probability (Y i) * r) :
    boxMass X (Function.update Y i H) / d ≤ boxMass X Y * r := by
  have rest : (∏ l ∈ univ.erase i, probability (Function.update Y i H l)) =
      ∏ l ∈ univ.erase i, probability (Y l) := by
    apply prod_congr rfl
    intro l m
    rw [Function.update_of_ne (mem_erase.mp m).1]
  unfold boxMass
  rw [←mul_prod_erase _ _ (mem_univ i),rest,Function.update_self,
    ←mul_prod_erase univ (fun l => probability (Y l)) (mem_univ i)]
  have nn : 0 ≤ probability X * ∏ l ∈ univ.erase i, probability (Y l) :=
    mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h nn).trans_eq ?_) <;> ring

theorem box_replace_two (i q : Fin n) (ne : i ≠ q) (H G : Ticket → Prop)
    (d e r s : ℚ) (pd : 0 ≤ d) (ns : 0 ≤ s)
    (hi : probability H / d ≤ probability (Y i) * r)
    (hq : probability G / e ≤ probability (Y q) * s) :
    boxMass X (Function.update (Function.update Y i H) q G) / (d*e) ≤ boxMass X Y * (r*s) := by
  have a := box_replace X Y i H d r hi
  have b := box_replace X (Function.update Y i H) q G e s (by
    rw [Function.update_of_ne ne.symm]; exact hq)
  rw [show ∀ x : ℚ, x / (d*e) = x / e / d from fun x => by ring]
  refine (div_le_div_of_nonneg_right b pd).trans ?_
  rw [mul_div_right_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right a ns

#print axioms box_replace_two
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
