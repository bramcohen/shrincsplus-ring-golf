import Alias29TreeLeafSim
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
open Alias29.Images.Tree (htN below_sp coefBufA coefBufB)
open Alias29.Images.Tree (shl_ofNat)
abbrev KIND_REP : Nat := 8
def CODE_hout_nodem := unpack 32 13 Sections.CODE_hout_nodem
private def hnmBlk : List (BitVec 32) := CODE_hout_nodem.take 12
shrincs_block hnmSym := symRun {} hnmBlk 0x1000#64 20
def DBL : Nat → Bool | _ => true
def LEAF_RADIX (l : Nat) : Nat := bif DBL l then HI_A * 2 ^ 119 else MERKLE_RADIX
def InLeaf (l : Nat) (x : Node) : Prop := x.toNat < LEAF_RADIX l
instance (l : Nat) (x : Node) : Decidable (InLeaf l x) := inferInstanceAs (Decidable (x.toNat < LEAF_RADIX l))
def leafNodeOf (l : Nat) (ans : BitVec 256) : Node :=
 bif DBL l then BitVec.ofNat 129 ((ans.extractLsb' 0 119).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 119) else merkleNodeOf ans
def wireRep (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) : Query :=
 mkQuery 1 (by decide) fun w =>
  if w = 0 then packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 j 0
  else if w = 1 then BitVec.ofNat 64 word1
  else if w = 2 then x.extractLsb' 0 64
  else if w = 3 then x.extractLsb' 64 64
  else if w = 4 then x.extractLsb' 128 64
  else if w = 5 then x.extractLsb' 192 64
  else 0
def wireFoldLeaf (l tree lf : Nat) (es : List Node) : Query := wireCircuit 1 (by decide) KIND_WOTS_LEAF l tree lf 0 0 es
def wireLeaf2 (l tree lf : Nat) (x : BitVec 256) : Query := wireRep KIND_WOTS_LEAF l tree lf 0 0 x
def leafFinM (l tree lf : Nat) (ans : BitVec 256) : OracleComp HashSpec Node :=
 bif DBL l then hQuery (wireLeaf2 l tree lf ans) >>= fun a => pure (leafNodeOf l a) else pure (leafNodeOf l ans)
end Alias29.Images.FieldTree
