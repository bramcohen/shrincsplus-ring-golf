import Uniform2754IncompleteD1RowGuard
import Uniform2754IncompleteD1RowTransfer
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 1024

def auditRows (w q n a b den x y : ℕ) :=
  guard ((2*q+1)*w) n ((q+1)*w) x &&
  guard w (n*(2*q+1)) a x &&
  guard w (n*(2*q+1)) b y &&
  checkTransfer w q n den x y

theorem auditRowsLe {w q n a b den x y : ℕ} (hw : 0 < w) (ha : a ≤ w) (hb : b ≤ w)
    (room : (q+1)*2^a*((q+1)*q.factorial) < 2^w) (cap : q.factorial < 2^w)
    (space : den*q.factorial*2^b < 2^w)
    (ok : auditRows w q n a b den x y = true) {i j : ℕ} (hi : i < n) (hj : j ≤ q) :
    strictThin q (mass q (field w q x i)) j ≤ den * mass q (field w q y i) j := by
  simp only [auditRows,Bool.and_eq_true] at ok
  have l := ((guardIff hw ha).mp ok.1.1.2).2
  have r := ((guardIff hw hb).mp ok.1.2).2
  have small (k : ℕ) : den*q.factorial * digit w k y < 2^w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (r k).le) space
  apply transferLe hw (field w q x) hi hj (fun k _ => rowRoom l room k) cap small
  rw [rowsGuardEq hw ok.1.1.1]
  exact ok.2

theorem audit28 {q n den x y : ℕ} (hq : q ≤ 28) (hd : den ≤ 2^176)
    (ok : auditRows 704 q n 544 384 den x y = true) {i j : ℕ} (hi : i < n) (hj : j ≤ q) :
    strictThin q (mass q (field 704 q x i)) j ≤ den * mass q (field 704 q y i) j := by
  have fac := Nat.factorial_le hq
  have le := Nat.succ_le_succ hq
  refine auditRowsLe (by decide) (by decide) (by decide) ?_ ?_ ?_ ok hi hj
  · exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ le)
      (Nat.mul_le_mul le fac)) (by decide)
  · exact lt_of_le_of_lt fac (by decide)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd fac)) (by decide)

#print axioms audit28
end Uniform2754.SideEval.Wide.Thinning
