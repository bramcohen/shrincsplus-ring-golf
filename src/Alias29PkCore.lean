import Alias29StartStrip
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open Startup
def PK_MOD : Nat := 2^128 / 5
theorem pk_r_mul_mod : 5 * PK_MOD = 2^128-1 := by decide
def pkSumOf (x y : Node) : Nat := (x.toNat / 524288 + y.toNat / 524288) % 5
theorem pkSumOf_lt (x y : Node) : pkSumOf x y < 5 := Nat.mod_lt _ (by decide)
def pkRootOf (p : Node × Node) (a : BitVec 256) : PublicKey :=
   BitVec.ofNat 128 (pkSumOf p.1 p.2 + 5 * (a.toNat % PK_MOD))
theorem pkRootOf_nat (p : Node × Node) (a : BitVec 256) :
    (pkRootOf p a).toNat = pkSumOf p.1 p.2 + 5 * (a.toNat % PK_MOD) := by
  have hl := pkSumOf_lt p.1 p.2
  rw [pkRootOf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold PK_MOD;omega)]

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
#print axioms pkRootOf_nat
end Alias29.Images.Pk
