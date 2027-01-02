import LeafAllChain

/-! A constructive lower signer execution trace. Each hash constructor
checks the live ECALL, its arguments and a one-block input. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 850000

inductive Exact (h : Hash) : MachineState → MachineState → Nat → Nat → Nat → Prop where
  | steps {s t : MachineState} {k c : Nat} (trace : Steps Signer.image s k c t) :
      Exact h s t k c 0
  | hash {s : MachineState} (op : fetch Signer.image s = some (.base .ECALL))
      (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
      (one : (hashInput s).blocks = 1) :
      Exact h s (writeHash s (h (hashInput s))) 1 130 1
  | trans {s t u : MachineState} {k c b j d a : Nat}
      (first : Exact h s t k c b) (next : Exact h t u j d a) :
      Exact h s u (k+j) (c+d) (b+a)

variable {h : Hash} {s t : MachineState} {k c b j d a : Nat}

theorem Exact.price_eq (r : Exact h s t k c b) (i : k = j) (q : c = d) (l : b = a) :
    Exact h s t j d a := i ▸ q ▸ l ▸ r

theorem Exact.runs (r : Exact h s t k c b) : LeafMark.Runs .sign h s t k c b := by
  induction r with
  | steps st => exact LeafAll.steps (m := .sign) st
  | @hash s op mode valid one =>
    intro fuel
    change evalWithAnswerFn h (Riscv.execute Signer.image (fuel+1) s) = _
    rw [execute_hash fuel op mode valid,evalWithAnswerFn_bind,evalWithAnswerFn_map,one,Nat.mul_one]
    rfl
  | trans _ _ x y => exact LeafAll.join x y

end Alias29.U2752.LowerLeaf
