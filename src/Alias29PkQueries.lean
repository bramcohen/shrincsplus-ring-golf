import Alias29Query

/-! The three public-key finalization calls, independent of the
startup and RISC-V instruction proofs. -/

namespace Alias29.Images.Startup

abbrev Node := BitVec 128
def nodeLo0 (nd : Node) := nd.extractLsb' 0 64
def nodeLo1 (nd : Node) := nd.extractLsb' 64 64

end Alias29.Images.Startup

namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open Startup

def PK_MOD : Nat := 2^128 / 5
def pkSumOf (x y : Node) : Nat := (x.toNat / 524288 + y.toNat / 524288) % 5
def pkRootOf (p : Node × Node) (a : BitVec 256) : PublicKey :=
   BitVec.ofNat 128 (pkSumOf p.1 p.2 + 5 * (a.toNat % PK_MOD))
def merge (p : Node × Node) : Query := Wire.mkQuery 1 (by decide) fun
  | 0 => 0x80003200
  | 2 => nodeLo0 p.1
  | 3 => nodeLo1 p.1
  | 4 => nodeLo0 p.2
  | 5 => nodeLo1 p.2
  | _ => 0
def header (j : Nat) := BitVec.ofNat 64 (0x80003a00+2^33*j)
def repeatQ (j : Nat) (a : BitVec 256) : Query := Wire.mkQuery 1 (by decide) fun
  | 0 => header j
  | 2 => a.extractLsb' 0 64
  | 3 => a.extractLsb' 64 64
  | 4 => a.extractLsb' 128 64
  | 5 => a.extractLsb' 192 64
  | _ => 0
def repeats (p : Node × Node) (a : BitVec 256) : OracleComp HashSpec PublicKey := do
  let b ← Scheme.hQuery (repeatQ 0 a)
  let c ← Scheme.hQuery (repeatQ 1 b)
  return pkRootOf p c
def root (p : Node × Node) := Scheme.hQuery (merge p) >>= repeats p

end Alias29.Images.Pk
