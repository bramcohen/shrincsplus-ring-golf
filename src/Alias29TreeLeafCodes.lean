import Alias29TreeLeafFrame
import Alias29TreeLeafOne
import Alias29TreeDoubleRun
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
set_option maxHeartbeats 420000
def entSG : TreeEnt := ⟨Sign.PC_CODE_run_chain, Sign.PC_CODE_run_fold, Sign.PC_CODE_fold_buf, Sign.PC_CODE_hout_nodem, Sign.PC_CODE_mulmod, Sign.PC_CODE_leaf_pos, Sign.PC_CODE_SG_ht_leaf, Sign.PC_CODE_ht_tree, Sign.PC_CODE_ms_search, Sign.PC_CODE_SG_dbl⟩
theorem fold_entSG : FoldAt Sign.image entSG.run_fold entSG.run_chain :=
 ⟨Sections.sign_CODE_run_fold_at, ⟨0x944fe06f#32, 2089284#21, Sections.sign_CODE_SG_fold_go_at, rfl, rfl⟩, Sections.sign_CODE_run_chain_at⟩
theorem tree_entSG : TreeLayout Sign.image entSG Sign.PC_CODE_open_pad := by
 have h := Sections.sign_CODE_SG_ht_leaf_at
 exact ⟨Sections.sign_CODE_run_chain_at,
  ⟨runFoldLow_of fold_entSG,runFoldHigh_of Sections.sign_CODE_run_fold_at,foldBuf_of Sections.sign_CODE_fold_buf_at⟩,
  ⟨Sections.sign_CODE_mulmod_at, Sections.sign_CODE_coefs_at, Sections.sign_CODE_poly_at_at⟩,
  CodeAt.sub h 0 33 (by decide),
  ⟨0xf0dff0ef#32, 2096908#21, CodeAt.sub h 33 1 (by decide), rfl, rfl⟩,
  CodeAt.sub h 34 18 (by decide),
  ⟨0x131010ef#32, 6448#21, CodeAt.sub h 52 1 (by decide), rfl, rfl⟩,
  CodeAt.sub h 53 10 (by decide),
  ⟨0x105010ef#32, 6404#21, CodeAt.sub h 63 1 (by decide), rfl, rfl⟩,
  CodeAt.sub h 64 5 (by decide),
  ⟨0x034010ef#32, 4148#21, CodeAt.sub h 69 1 (by decide), rfl, rfl⟩,
  CodeAt.sub h 70 11 (by decide),
  ⟨0x0a1010ef#32, 6304#21, CodeAt.sub h 81 1 (by decide), rfl, rfl⟩,
  CodeAt.sub h 82 14 (by decide),
  ⟨0x6ed010ef#32, 7916#21, CodeAt.sub h 96 1 (by decide), rfl, rfl⟩,
  CodeAt.sub h 97 12 (by decide)⟩
#print axioms tree_entSG
end Alias29.Images.FieldTree
