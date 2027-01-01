import TopAllowanceRoot

namespace Uniform2752.Top.Allowance

open RootRead
set_option autoImplicit false

structure RootChunkResult where
  factor : Nat
  bill : Nat
  total : Nat
  deriving DecidableEq

def rootChunk (L R : Sheet) : Nat → Nat → Nat → Nat → RootChunkResult
  | 0, _, r, w => ⟨r, w, 0⟩
  | n+1, i, r, w =>
    let r' := up r once
    let w' := rowBill L R (i+1) r'
    let rest := rootChunk L R n (i+1) r' w'
    ⟨rest.factor, rest.bill, (w'-w)*tail i + rest.total⟩

theorem rootChunk_append (L R : Sheet) (n k i r w : Nat) :
    let result := rootChunk L R n i r w
    increments L R (n+k) i r w =
      result.total + increments L R k (i+n) result.factor result.bill := by
  induction n generalizing i r w with
  | zero => simp only [rootChunk, Nat.zero_add, Nat.add_zero]
  | succ n ih =>
    have index : i + 1 + n = i + n.succ := by omega
    simp only [Nat.succ_add, increments, rootChunk]
    rw [ih, index, Nat.add_assoc]
#print axioms rootChunk_append

theorem rootChunk_append_of_eq (L R : Sheet) (n k i r w : Nat)
    (result : RootChunkResult) (h : rootChunk L R n i r w = result) :
    increments L R (n+k) i r w =
      result.total + increments L R k (i+n) result.factor result.bill := by
  simpa only [h] using rootChunk_append L R n k i r w
#print axioms rootChunk_append_of_eq

end Uniform2752.Top.Allowance
