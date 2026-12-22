import Uniform2754IncompleteD1RowAudit
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def makeKernel (w q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (makeKernel w q n)
      ((q.factorial / (q-n).factorial) <<< (n*w))

theorem makeKernelEq (w q n : ℕ) :
    makeKernel w q n = vec w n (fun k => q.factorial / (q-k).factorial) := by
  induction n with
  | zero => simp [makeKernel,vec,_root_.Alias29.Radix.encode]
  | succ n ih =>
    rw [makeKernel,ih,Nat.shiftLeft_eq,Nat.mul_comm n w,pow_mul]
    unfold vec _root_.Alias29.Radix.encode
    rw [sum_range_succ]
    rfl

def fastRows (q n den x y : ℕ) :=
  let w := 704
  let count := n*(2*q+1)
  let z := ((x * makeKernel w q q) >>> (q*w)) &&& rowMask w q n
  guard ((2*q+1)*w) n ((q+1)*w) x &&
  guard w count 544 x && guard w count 384 y &&
  fieldsLe w count z ((den*q.factorial)*y)

theorem fastRowsLe {q n den x y : ℕ} (hq : q ≤ 28) (hd : den ≤ 2^176)
    (ok : fastRows q n den x y = true) {i j : ℕ} (hi : i < n) (hj : j ≤ q) :
    strictThin q (mass q (field 704 q x i)) j ≤ den * mass q (field 704 q y i) j := by
  apply audit28 hq hd _ hi hj
  unfold fastRows at ok
  simp only [makeKernelEq] at ok
  exact ok

#print axioms fastRowsLe
end Uniform2754.SideEval.Wide.Thinning
