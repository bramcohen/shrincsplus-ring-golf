import Uniform2752InteriorBandGuardRuntime
import Uniform2752InteriorBandLaneDot
import Uniform2752InteriorBandTransportCheckG

/-! Transposed constant columns for InteriorTransportReuse2752. -/
namespace Uniform2752InteriorBandLane
open Uniform2752InteriorBandTransport Uniform2752InteriorBandTransportCheck
open Uniform2752InteriorBandTransportCheckG
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def valid (k m : Nat) (rs : List (List Nat)) (cs : List Nat) : Bool :=
  decide (rs.length ≤ 2^k) && rs.all (fun r => decide (r.sum ≤ 4040)) &&
    cs == columns m rs

theorem run_eq {k m : Nat} {rs : List (List Nat)} {cs : List Nat}
    (ok : valid k m rs cs = true) (a : List Nat) : run k m rs cs a = maxdot rs a := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ok
  unfold run
  split
  · rename_i h
    rw [ok.2]
    exact best_eq ok.1.1 ok.1.2 h.1 (by simpa using h.2)
  · rfl

theorem validN : valid 6 32 JN colN = true := by decide +kernel

theorem validG : valid 8 40 JG colG = true := by decide +kernel

theorem valid0 : valid 3 8 (LN.getD 0 []) col0 = true := by decide +kernel

theorem valid1 : valid 3 8 (LN.getD 1 []) col1 = true := by decide +kernel

theorem valid2 : valid 3 8 (LN.getD 2 []) col2 = true := by decide +kernel

theorem valid3 : valid 2 8 (LN.getD 3 []) col3 = true := by decide +kernel

theorem valid4 : valid 2 8 (LN.getD 4 []) col4 = true := by decide +kernel

theorem valid5 : valid 1 8 (LN.getD 5 []) col5 = true := by decide +kernel

theorem joint_eq (z : Bool) (a : List Nat) :
    joint z a = maxdot (if z then FG else FN).joint a := by
  cases z
  · exact run_eq validN a
  · exact run_eq validG a

theorem late_eq (k : Nat) (a : List Nat) :
    late k a = maxdot (LN.getD k []) a := by
  match k with
  | 0 => exact run_eq valid0 a
  | 1 => exact run_eq valid1 a
  | 2 => exact run_eq valid2 a
  | 3 => exact run_eq valid3 a
  | 4 => exact run_eq valid4 a
  | 5 => exact run_eq valid5 a
  | _+6 => rfl

#print axioms joint_eq
#print axioms late_eq
end Uniform2752InteriorBandLane
