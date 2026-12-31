import Alias29SrSort
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
def CODE_ms_go := unpack 32 16 Sections.CODE_ms_go
def CODE_ms_search := unpack 32 361 Sections.CODE_ms_search
def CODE_ms_base := unpack 32 5 Sections.CODE_ms_base
def CODE_ms_kids := unpack 32 15 Sections.CODE_ms_kids
def CODE_ms_hjoin := unpack 32 15 Sections.CODE_ms_hjoin
def CODE_ms_htip := unpack 32 24 Sections.CODE_ms_htip
def CODE_ms_append := unpack 32 14 Sections.CODE_ms_append
def CODE_ms_link := unpack 32 33 Sections.CODE_ms_link
def CODE_ms_mark := unpack 32 28 Sections.CODE_ms_mark
def CODE_ms_twins := unpack 32 78 Sections.CODE_ms_twins
def CODE_ms_pair := unpack 32 10 Sections.CODE_ms_pair
def CODE_ms_next_pair := unpack 32 18 Sections.CODE_ms_next_pair
def CODE_ms_read := unpack 32 30 Sections.CODE_ms_read
def CODE_hash_merge_m := unpack 32 20 Sections.CODE_hash_merge_m
abbrev MS_SB : Nat := 0x58c000
abbrev MS_ENT_END : Nat := 0x58c000
abbrev MS_TAB : Nat := 0x5b8000
abbrev MS_TAB_END : Nat := 0xdd3000
abbrev SKIP_K : Nat := 13
inductive Tr
 | tip (r : Nat)
 | join (b n : Nat) (l r : Tr)
 deriving Repr, DecidableEq
namespace Tr
def cap : Tr → Nat
 | tip r => r
 | join _ n _ _ => n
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
def agree (b : Nat) (x y : Node) : Bool := x.toNat % 2 ^ b == y.toNat % 2 ^ b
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
inductive PSt
 | tip (es : List PEnt)
 | join (es : List PEnt) (l r : PSt) (s : Nat) (q : List (Nat × Nat))
namespace PSt
def es : PSt → List PEnt
 | tip es => es
 | join es _ _ _ _ => es
def at' (st : PSt) (j : Nat) : Node := (st.es.getD j default).v
end PSt
def newP (b : Nat) (X Y : List PEnt) (s : Nat) : List (Nat × Nat) :=
 if s % 2 = 0 then
  match X[s / 2]? with
  | none => []
  | some x => ((List.range (min (s / 2) Y.length)).filter fun j => agree b x.v (Y.getD j default).v).map fun j => (s / 2, j)
 else
  match Y[s / 2]? with
  | none => []
  | some y => ((List.range (min (s / 2 + 1) X.length)).filter fun j => agree b (X.getD j default).v y.v).map fun j => (j, s / 2)
def askP (c : Ctx) (k i : Nat) (l r : PSt) (p : Nat × Nat) : OracleComp HashSpec PEnt := do
 let a ← hQuery (c.ask k i 0 (l.at' p.1) (r.at' p.2))
 pure ⟨merkleNodeOf a, p.1, p.2⟩
def pairsP (b : Nat) (l r : PSt) (L R : List Nat) : List (Nat × Nat) :=
 L.flatMap fun x => (R.filter fun y => agree b (l.at' x) (r.at' y)).map fun y => (x, y)
def useP (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : List (Nat × Nat) → List PEnt → List Nat → OracleComp HashSpec (List PEnt × List Nat)
 | [], es, out => pure (es, out)
 | p :: ps, es, out =>
   match F.findIdx? fun e => e.li == p.1 && e.ri == p.2 with
   | some j => useP c k i l r F ps es (out ++ [j])
   | none => do
      let e ← askP c k i l r p
      useP c k i l r F ps (es ++ [e]) (out ++ [es.length])
end Alias29.Images.FieldTree.Sr
end E1SearchP
section E1SearchUP
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
end Alias29.Images.FieldTree.Sr
end E1SearchUP
