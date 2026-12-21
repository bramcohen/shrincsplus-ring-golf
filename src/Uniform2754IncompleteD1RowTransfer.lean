import Uniform2754IncompleteD1RowRead
import Uniform2754IncompleteD1FieldLe
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def transfer (w q n x : ℕ) :=
  ((x * strictKernel w q) >>> (q*w)) &&& rowMask w q n

theorem transferEq {w q n i j : ℕ} (hw : 0 < w) (x : ℕ → ℕ → ℕ) (hi : i < n)
    (h : ∀ i < n, scaledRoom w q (x i)) (cap : q.factorial < 2^w) (hj : j ≤ q) :
    digit w (i*(2*q+1)+j) (transfer w q n (scaledRows w q n x)) =
      j.factorial * strictThin q (mass q (x i)) j := by
  rw [transfer,digitLand,maskDigit hw hi hj,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show digit w _ _ < 2^w from Nat.mod_lt _ (by positivity)),
    ←scaledDigit x hi h cap j,nestedDigit (by omega : q+j < 2*q+1)]
  unfold digit
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,←Nat.add_mul,
    show q+(i*(2*q+1)+j) = i*(2*q+1)+(q+j) by omega]

def checkTransfer (w q n den x y : ℕ) :=
  fieldsLe w (n*(2*q+1)) (transfer w q n x) ((den*q.factorial)*y)

theorem transferLe {w q n i j den y : ℕ} (hw : 0 < w) (x : ℕ → ℕ → ℕ)
    (hi : i < n) (hj : j ≤ q) (h : ∀ i < n, scaledRoom w q (x i))
    (cap : q.factorial < 2^w) (small : ∀ k, den*q.factorial * digit w k y < 2^w)
    (ok : checkTransfer w q n den (scaledRows w q n x) y = true) :
    strictThin q (mass q (x i)) j ≤ den * mass q (fun k => digit w (i*(2*q+1)+k) y) j := by
  have le := scaledLe hw ok small (i*(2*q+1)+j)
  rw [transferEq hw x hi h cap hj,mul_assoc,
    ←massFactor hj (fun k => digit w (i*(2*q+1)+k) y),mul_left_comm den] at le
  exact Nat.le_of_mul_le_mul_left le (Nat.factorial_pos _)

#print axioms transferLe
end Uniform2754.SideEval.Wide.Thinning
