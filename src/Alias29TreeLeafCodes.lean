import Alias29TreeLeafRun
import Alias29TreeFoldRun
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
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
def entKG : TreeEnt := ⟨Keygen.PC_CODE_run_chain, Keygen.PC_CODE_run_fold, Keygen.PC_CODE_fold_buf, Keygen.PC_CODE_hout_nodem, Keygen.PC_CODE_mulmod, Keygen.PC_CODE_leaf_pos, Keygen.PC_CODE_ht_leaf, Keygen.PC_CODE_ht_tree, Keygen.PC_CODE_ms_search, Keygen.PC_CODE_KG_dbl⟩
theorem fold_entKG : FoldAt Keygen.image entKG.run_fold entKG.run_chain :=
  ⟨Sections.keygen_CODE_run_fold_at, ⟨0x819ff06f#32, 2095128#21, Sections.keygen_CODE_KG_fold_go_at, rfl, rfl⟩, Sections.keygen_CODE_run_chain_at⟩
theorem tree_entKG : TreeLayout Keygen.image entKG entKG.run_fold := by
  have h := Sections.keygen_CODE_ht_leaf_at
  exact ⟨Sections.keygen_CODE_run_chain_at,
    ⟨runFoldLow_of fold_entKG,runFoldHigh_of Sections.keygen_CODE_run_fold_at,foldBuf_of Sections.keygen_CODE_fold_buf_at⟩,
    ⟨Sections.keygen_CODE_mulmod_at, Sections.keygen_CODE_coefs_at, Sections.keygen_CODE_poly_at_at⟩,
    CodeAt.sub h 0 33 (by decide),
    ⟨0xf0dff0ef#32, 2096908#21, CodeAt.sub h 33 1 (by decide), rfl, rfl⟩,
    CodeAt.sub h 34 18 (by decide),
    ⟨0x25c000ef#32, 604#21, CodeAt.sub h 52 1 (by decide), rfl, rfl⟩,
    CodeAt.sub h 53 10 (by decide),
    ⟨0x230000ef#32, 560#21, CodeAt.sub h 63 1 (by decide), rfl, rfl⟩,
    CodeAt.sub h 64 5 (by decide),
    ⟨0x218000ef#32, 536#21, CodeAt.sub h 69 1 (by decide), rfl, rfl⟩,
    CodeAt.sub h 70 11 (by decide),
    ⟨0x1cc000ef#32, 460#21, CodeAt.sub h 81 1 (by decide), rfl, rfl⟩,
    CodeAt.sub h 82 14 (by decide),
    ⟨0x2ec000ef#32, 748#21, CodeAt.sub h 96 1 (by decide), rfl, rfl⟩,
    CodeAt.sub h 97 12 (by decide)⟩
theorem dbl_entKG : DoubleAt Keygen.image entKG := by
  have h := Sections.keygen_CODE_KG_dbl_at
  exact ⟨Sections.keygen_CODE_hout_nodem_at, CodeAt.sub h 0 4 (by decide), CodeAt.sub h 5 24 (by decide),
    ⟨0xf1cff0ef#32, 2094876#21, CodeAt.sub h 29 1 (by decide), rfl, rfl⟩, CodeAt.sub h 30 6 (by decide)⟩
#print axioms tree_entKG
#print axioms dbl_entKG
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
theorem dbl_entSG : DoubleAt Sign.image entSG := by
  have h := Sections.sign_CODE_SG_dbl_at
  exact ⟨Sections.sign_CODE_hout_nodem_at, CodeAt.sub h 0 4 (by decide), CodeAt.sub h 5 24 (by decide),
    ⟨0xb1dfd0ef#32, 2087708#21, CodeAt.sub h 29 1 (by decide), rfl, rfl⟩, CodeAt.sub h 30 6 (by decide)⟩
#print axioms tree_entSG
#print axioms dbl_entSG

end Alias29.Images.FieldTree
