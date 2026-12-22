import Uniform2754IncompleteD1RowRead
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def field (w q x i k : ℕ) := digit w (i*(2*q+1)+k) x

theorem rowsGuardEq {w q n x : ℕ} (hw : 0 < w)
    (ok : guard ((2*q+1)*w) n ((q+1)*w) x = true) :
    scaledRows w q n (field w q x) = x := by
  have width : 0 < (2*q+1)*w := by positivity
  have le := Nat.mul_le_mul_right w (by omega : q+1 ≤ 2*q+1)
  obtain ⟨lim,low⟩ := (guardIff width le).mp ok
  refine Eq.trans ?_ ((vecDigit _ _ _).trans (Nat.mod_eq_of_lt lim))
  apply same
  intro i _
  refine Eq.trans ?_ ((vecDigit _ _ _).trans (Nat.mod_eq_of_lt (low i)))
  apply same
  intro k hk
  exact (nestedDigit (by omega : k < 2*q+1) i x).symm

theorem rowRoom {w q work x : ℕ} (small : Below w (2^work) x)
    (room : (q+1)*2^work*((q+1)*q.factorial) < 2^w) (i : ℕ) :
    scaledRoom w q (field w q x i) := by
  apply lt_of_le_of_lt _ room
  apply Nat.mul_le_mul_right
  refine le_trans (sum_le_sum (fun k (_ : k ∈ range (q+1)) =>
    (small (i*(2*q+1)+k)).le)) ?_
  simp

#print axioms rowsGuardEq
#print axioms rowRoom
end Uniform2754.SideEval.Wide.Thinning
