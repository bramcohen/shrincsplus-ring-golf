import SignLogA5PrfTrace2752

/-! Group refresh and complete HT3 leaf calls. See SignLogA5LeafCalls2752.md. -/
namespace Alias29.U2752.Signer.HT3Marks.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open Uniform2752.Asked (calls calls_bind calls_pure)
open HT3.Launch.Group (CallTrace)
open LeafMark (Mode)
open HT3Coeff (coefs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {g i k : Nat} {h : Hash} {sk : SecretKey}

theorem noRefresh (sk : SecretKey) (h : Hash) (n : Nat) (co : List Nat)
    (start : 0 < k → i % 12 ≠ 0) (room : i % 12 + k ≤ 12) :
    calls h (Top.walk sk (k+n) i co) =
      leafCalls h i k co ++ calls h (Top.walk sk n (i+k) co) := by
  induction k generalizing i with
  | zero => rw [Nat.zero_add,Nat.add_zero,leafCalls,List.nil_append]
  | succ k ih =>
    have tail := ih (i := i+1) (by omega) (by omega)
    rw [Nat.succ_add,Top.walk,Top.refresh,if_neg (start (by omega)),leafCalls]
    simp only [calls_bind,calls_pure,evalWithAnswerFn_pure,List.nil_append,List.append_nil]
    rw [tail,List.append_assoc,show i+1+k = i+(k+1) by omega]

#print axioms noRefresh
end Alias29.U2752.Signer.HT3Marks.Ordered
