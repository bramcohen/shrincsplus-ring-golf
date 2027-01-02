import Alias29Rv

/-! Definitionally transparent symbolic-IR shorthands for `RegFile.init` result blocks. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

abbrev eC (n : Nat) : E := .c (BitVec.ofNat 64 n)
abbrev eR (r : Reg) : E := .reg r
abbrev mA (r : Reg) (n : Nat) : Addr := ⟨some (.reg r), BitVec.ofNat 64 n⟩
abbrev bA (a b : E) : E := .bin .add a b
abbrev bS (a b : E) : E := .bin .sub a b
abbrev bM (a b : E) : E := .bin .mul a b
abbrev bL (a b : E) : E := .bin .sll a b
abbrev bR (a b : E) : E := .bin .srl a b
abbrev bN (a b : E) : E := .bin .and a b
abbrev bO (a b : E) : E := .bin .or a b
abbrev bX (a b : E) : E := .bin .xor a b

end ShrincsGolfCandidate.M167_2832.Machine.Rv
