import Alias29SrSort
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
def CODE_ms_search := unpack 32 361 Sections.CODE_ms_search
def CODE_ms_base := unpack 32 5 Sections.CODE_ms_base
def CODE_ms_kids := unpack 32 15 Sections.CODE_ms_kids
def CODE_ms_hjoin := unpack 32 15 Sections.CODE_ms_hjoin
def CODE_ms_htip := unpack 32 24 Sections.CODE_ms_htip
def CODE_ms_append := unpack 32 14 Sections.CODE_ms_append
def CODE_ms_mark := unpack 32 28 Sections.CODE_ms_mark
def CODE_ms_twins := unpack 32 78 Sections.CODE_ms_twins
def CODE_ms_pair := unpack 32 10 Sections.CODE_ms_pair
def CODE_ms_next_pair := unpack 32 18 Sections.CODE_ms_next_pair
def CODE_hash_merge_m := unpack 32 20 Sections.CODE_hash_merge_m
abbrev MS_SB : Nat := 0x58c000
abbrev MS_ENT_END : Nat := 0x58c000
abbrev MS_TAB : Nat := 0x5b8000
abbrev MS_TAB_END : Nat := 0xdd3000
inductive Tr
 | tip (r : Nat)
 | join (b n : Nat) (l r : Tr)
 deriving Repr, DecidableEq
namespace Tr
end Tr
inductive VT
 | low (v : Node) (nonce : Nat)
 | up (v : Node) (l r : VT)
 deriving DecidableEq
instance : Inhabited VT := ⟨.low 0 0⟩
namespace VT
end VT
structure Ctx where
 ask : Nat → Nat → Nat → Node → Node → Query
 lv : Nat → Nat → Node × Node
end Alias29.Images.FieldTree.Sr
section E1SearchP
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
structure PEnt where
 v : Node
 li : Nat
 ri : Nat
 deriving DecidableEq, Inhabited
namespace PSt
end PSt
end Alias29.Images.FieldTree.Sr
end E1SearchP
section E1SearchUP
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
end Alias29.Images.FieldTree.Sr
end E1SearchUP
