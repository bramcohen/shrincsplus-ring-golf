import Alias29PreLink
import Alias29TreeLeafPos
import Alias29TreeStack
/- Adapted from the 2756 upper tree loop to the Alias29 signing image. -/
namespace Alias29.Images.FieldTree.Hts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside Ret)
open Alias29.Images.Tree (coefBufA coefBufB htN htHeight htDeep shallow leafIdx below_sp shl_ofNat rv64_remu_ofNat leafPos_spec)
open Alias29.Images.FieldTree.Pre (ADDR_AUTH0)
set_option maxRecDepth 6400
set_option maxHeartbeats 325000
set_option linter.unusedSimpArgs false
def CODE_ht_tree := unpack 32 87 Sections.CODE_ht_tree
def CODE_leaf_pos := unpack 32 7 Sections.CODE_leaf_pos
def treeC0 := (CODE_ht_tree.drop 0).take 32
def treeC1 := (CODE_ht_tree.drop 33).take 17
def treeC2 := (CODE_ht_tree.drop 51).take 5
def treeC3 := (CODE_ht_tree.drop 57).take 16
def treeC4 := (CODE_ht_tree.drop 74).take 13
structure Layout (image : Image) (E : TreeEnt) (pad : Word) : Prop where
  layout : TreeLayout image E pad
  dbl : DoubleAt image E
  leaf_pos : CodeAt image E.leaf_pos CODE_leaf_pos
  ht_tree_s0 : CodeAt image (E.ht_tree + 0x0#64) treeC0
  ht_tree_c0 : CallAt image (E.ht_tree + 0x80#64) (E.field + FIELD_coefs)
  ht_tree_s1 : CodeAt image (E.ht_tree + 0x84#64) treeC1
  ht_tree_c1 : CallAt image (E.ht_tree + 0xc8#64) E.ht_leaf
  ht_tree_s2 : CodeAt image (E.ht_tree + 0xcc#64) treeC2
  ht_tree_c2 : CallAt image (E.ht_tree + 0xe0#64) E.leaf_pos
  ht_tree_s3 : CodeAt image (E.ht_tree + 0xe4#64) treeC3
  ht_tree_c3 : CallAt image (E.ht_tree + 0x124#64) E.ms_search
  ht_tree_s4 : CodeAt image (E.ht_tree + 0x128#64) treeC4

theorem treeAt_SG : Layout Sign.image entSG Sign.PC_CODE_open_pad := by
  have h := Sections.sign_CODE_ht_tree_at
  exact ⟨tree_entSG,dbl_entSG,Sections.sign_CODE_leaf_pos_at,
    CodeAt.sub h 0 32 (by decide),
    ⟨0xc1dff0ef#32,2096156#21,CodeAt.sub h 32 1 (by decide),rfl,rfl⟩,
    CodeAt.sub h 33 17 (by decide),
    ⟨0xd85ff0ef#32,2096516#21,CodeAt.sub h 50 1 (by decide),rfl,rfl⟩,
    CodeAt.sub h 51 5 (by decide),
    ⟨0xd51ff0ef#32,2096464#21,CodeAt.sub h 56 1 (by decide),rfl,rfl⟩,
    CodeAt.sub h 57 16 (by decide),
    ⟨0xf19fe0ef#32,2092824#21,CodeAt.sub h 73 1 (by decide),rfl,rfl⟩,
    CodeAt.sub h 74 13 (by decide)⟩

#print axioms treeAt_SG
end Alias29.Images.FieldTree.Hts
