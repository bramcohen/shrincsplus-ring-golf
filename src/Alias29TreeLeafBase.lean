import Alias29TreeFold
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images.Tree (htN coefBufA coefBufB)
abbrev ADDR_WOTS_DIGS := 0x1260#64
def CODE_ht_leaf := unpack 32 109 Sections.CODE_ht_leaf
def CODE_ht_leaf_s1 := (CODE_ht_leaf.drop 34).take 18
def CODE_ht_leaf_s2 := (CODE_ht_leaf.drop 53).take 10
def CODE_ht_leaf_s3 := (CODE_ht_leaf.drop 64).take 5
def leafC4 := (CODE_ht_leaf.drop 70).take 11
def leafC5 := (CODE_ht_leaf.drop 82).take 14
def CODE_ht_leaf_s5 := (CODE_ht_leaf.drop 97).take 12
def CallAt (image : Image) (pc target : BitVec 64) : Prop :=
 ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x1 off)) ∧ pc + RiscvZkvm.Rv64.signExtend21 off = target
structure FieldAt (image : Image) (b : BitVec 64) : Prop where
 mulmod : CodeAt image b mulmodC
 coefs : CodeAt image (b + FIELD_coefs) coefsC
 poly_at : CodeAt image (b + FIELD_poly_at) polyAtC
structure TreeEnt where
 run_chain : BitVec 64
 run_fold : BitVec 64
 fold_buf : BitVec 64
 hout_nodem : BitVec 64
 field : BitVec 64
 leaf_pos : BitVec 64
 ht_leaf : BitVec 64
 ht_tree : BitVec 64
 ms_search : BitVec 64
 dbl : BitVec 64
structure FoldRuns (image : Image) (E : TreeEnt) : Prop where
 low : RunFoldLow image E.run_fold
 high : RunFoldHigh image E.run_fold
 buf : FoldBuf image E.fold_buf
structure TreeLayout (image : Image) (E : TreeEnt) (fullChain : BitVec 64) : Prop where
 run_chain : CodeAt image E.run_chain CODE_run_chain
 fold : FoldRuns image E
 field : FieldAt image E.field
 ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x0#64) (CODE_ht_leaf.take 33)
 ht_leaf_c0 : CallAt image (E.ht_leaf + 0x84#64) (E.field + FIELD_poly_at)
 ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x88#64) CODE_ht_leaf_s1
 ht_leaf_c1 : CallAt image (E.ht_leaf + 0xd0#64) E.run_fold
 ht_leaf_s2 : CodeAt image (E.ht_leaf + 0xd4#64) CODE_ht_leaf_s2
 ht_leaf_c2 : CallAt image (E.ht_leaf + 0xfc#64) E.run_fold
 ht_leaf_s3 : CodeAt image (E.ht_leaf + 0x100#64) CODE_ht_leaf_s3
 ht_leaf_c3 : CallAt image (E.ht_leaf + 0x114#64) fullChain
 ht_leaf_s4 : CodeAt image (E.ht_leaf + 0x118#64) leafC4
 ht_leaf_c5 : CallAt image (E.ht_leaf + 0x144#64) E.fold_buf
 ht_leaf_s6 : CodeAt image (E.ht_leaf + 0x148#64) leafC5
 ht_leaf_c4 : CallAt image (E.ht_leaf + 0x180#64) E.dbl
 ht_leaf_s5 : CodeAt image (E.ht_leaf + 0x184#64) CODE_ht_leaf_s5
macro "mout" : tactic => `(tactic| (
 simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, BitVec.toNat_add, BitVec.toNat_ofNat] at *
 omega))
end Alias29.Images.FieldTree
