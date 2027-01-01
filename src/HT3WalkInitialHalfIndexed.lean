import Top2752ScanIndices

/-! Statement and proofs; built by the lead before landing.

The initial half of any two child shapes satisfies the index bounds. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

private theorem init_ix : ∀ S : Shape, Indexed S (St.init S)
  | .tip _ => ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  | .join _ l r => ⟨Nat.zero_le _, init_ix l, init_ix r,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem initial_half_indexed (sl sr : Shape) :
    HalfIndexed 1 sl sr ⟨St.init sl, St.init sr, 0, []⟩ :=
  ⟨init_ix sl, init_ix sr, fun _ h => absurd h List.not_mem_nil⟩

#print axioms initial_half_indexed
end Alias29.U2752.Top.Mem
