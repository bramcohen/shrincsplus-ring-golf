import Uniform2754IncompleteD1StartDigit
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def firstOutput (q u : ℕ) := estimate q (q+1) 176 (startRows q u)

def firstMass (q u k j : ℕ) := mass q (field 704 q (firstOutput q u) k) j

theorem startIncoming {q u k j : ℕ} (hq : q ≤ 28) (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (hk : k ≤ q) (hj : j < k) :
    q.factorial * startUnit q u k * k.choose j ≤ 2^k * firstMass q u k j := by
  have ok := startVerified hq hu
  have chk := ok
  rw [startReady,Bool.and_eq_true] at chk
  have le := estimateLe hq le_rfl chk.2 (Nat.lt_succ_of_le hk) (hj.le.trans hk)
  let v := field 704 q (startRows q u) k
  have one : k.choose j * mass q v k ≤ strictThin q (mass q v) j := by
    unfold strictThin
    refine le_trans ?_ (single_le_sum (f := fun i => if j < i then i.choose j * mass q v i else 0)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hk)))
    rw [if_pos hj]
  have a := one.trans le
  have eq : mass q v k = q.factorial * startUnit q u k * 2^(176-k) := by
    unfold mass v
    rw [atDiagonal ok hk hk,if_pos rfl,startField,←Nat.mul_assoc,←Nat.mul_assoc,
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)]
  rw [eq] at a
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(176-k) by positivity)
  calc
    _ = k.choose j * (q.factorial * startUnit q u k * 2^(176-k)) := by ac_rfl
    _ ≤ 2^176 * firstMass q u k j := a
    _ = _ := by
      rw [mul_right_comm (2^k) (firstMass _ _ _ _),←pow_add,Nat.add_sub_of_le (by omega : k ≤ 176)]

#print axioms startIncoming
end Uniform2754.SideEval.Wide.Thinning
