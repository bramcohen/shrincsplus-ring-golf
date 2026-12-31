import Alias29TreeCoef
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
abbrev HI_A : Nat := 131
abbrev MERKLE_RADIX : Nat := HI_A * 2 ^ 120
abbrev ADDR_HOUT : Word := 0x1040#64
abbrev ADDR_HBUF : Word := 0x1000#64
def chainNodeOf (ans : BitVec 256) : Node :=
 BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121)
theorem hiMaskOf_pair (l r : Node) : hiMaskOf [l, r] = nodeHiBit l + 2 * nodeHiBit r := by
 simp [hiMaskOf]; ring
end Alias29.Images.FieldTree
