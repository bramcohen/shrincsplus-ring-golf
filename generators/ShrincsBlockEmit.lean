import Alias29RvPath
import Std.Data.HashMap

/-! Dev-only DAG-sharing Lean literal serializer for `shrincs_block` materialization.

Used by `generators/MaterializeShrincsBlock.py` under a dev build to serialize
already-evaluated `Result` values (`<base>.res`) into compact, DAG-shared plain
Lean source (`let e0 : E := ...; { RegFile.init with ... }`) with zero native
tactics or foreign hooks. Not part of the submission closure. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv.Emit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

private def fmtWord (w : Word) : String :=
  let n := w.toNat
  if n < 256 then s!"{n}#64"
  else s!"0x{String.ofList (Nat.toDigits 16 n)}#64"

private def fmtReg : Reg → String
  | .x0 => ".x0" | .x1 => ".x1" | .x2 => ".x2" | .x3 => ".x3"
  | .x4 => ".x4" | .x5 => ".x5" | .x6 => ".x6" | .x7 => ".x7"
  | .x8 => ".x8" | .x9 => ".x9" | .x10 => ".x10" | .x11 => ".x11"
  | .x12 => ".x12" | .x13 => ".x13" | .x14 => ".x14" | .x15 => ".x15"
  | .x16 => ".x16" | .x17 => ".x17" | .x18 => ".x18" | .x19 => ".x19"
  | .x20 => ".x20" | .x21 => ".x21" | .x22 => ".x22" | .x23 => ".x23"
  | .x24 => ".x24" | .x25 => ".x25" | .x26 => ".x26" | .x27 => ".x27"
  | .x28 => ".x28" | .x29 => ".x29" | .x30 => ".x30" | .x31 => ".x31"

private def fmtLoadKind : LoadKind → String
  | .d => ".d" | .w => ".w" | .wu => ".wu"
  | .h => ".h" | .hu => ".hu" | .b => ".b" | .bu => ".bu"

private def fmtStoreKind : StoreKind → String
  | .d => ".d" | .w => ".w" | .h => ".h" | .b => ".b"

private def fmtWordOp (op : WordOp) : String :=
  let s := toString (repr op)
  match s.splitOn "." |>.getLast? with
  | some name => "." ++ name
  | none => s

private def fmtBinOp : BinOp → String
  | .add => ".add" | .sub => ".sub" | .and => ".and" | .or => ".or"
  | .xor => ".xor" | .sll => ".sll" | .srl => ".srl" | .sra => ".sra"
  | .slt => ".slt" | .sltu => ".sltu" | .mul => ".mul" | .mulh => ".mulh"
  | .mulhsu => ".mulhsu" | .mulhu => ".mulhu" | .div => ".div"
  | .divu => ".divu" | .rem => ".rem" | .remu => ".remu"
  | .w op => s!"(.w {fmtWordOp op})"
  | .st k bo => s!"(.st {fmtStoreKind k} {bo})"

private def fmtUnOp : UnOp → String
  | .ld k bo => s!"(.ld {fmtLoadKind k} {bo})"

private def fmtCmpOp : CmpOp → String
  | .eq => ".eq" | .ne => ".ne" | .lt => ".lt"
  | .ge => ".ge" | .ltu => ".ltu" | .geu => ".geu"

private def fmtStop : Stop → String
  | .fuel => ".fuel"
  | .endOfCode => ".endOfCode"
  | .branch => ".branch"
  | .jump => ".jump"
  | .ecall => ".ecall"

private def isAtomic : E → Bool
  | .c _ | .reg _ => true
  | _ => false

/-- Canonical key & structural DAG interning for `E`. -/
private structure InternState where
  keyToId : Std.HashMap String Nat := {}
  idToDef : Array String := #[]
  counts : Array Nat := #[]
  treeNodes : Nat := 0

private abbrev InternM := StateM InternState

private def internAtom : E → String
  | .c v => s!"(.c {fmtWord v})"
  | .reg r => s!"(.reg {fmtReg r})"
  | _ => ""

/-- Intern `e` and return its compact reference key (`@id` for non-atomic nodes, or inline atom). -/
private partial def internE (e : E) : InternM String := do
  modify fun s => { s with treeNodes := s.treeNodes + 1 }
  match e with
  | .c _ | .reg _ => return internAtom e
  | .ld a =>
    let ra ← internE a
    internCompound s!"(.ld {ra})"
  | .un op a =>
    let ra ← internE a
    internCompound s!"(.un {fmtUnOp op} {ra})"
  | .bin op a b =>
    let ra ← internE a
    let rb ← internE b
    internCompound s!"(.bin {fmtBinOp op} {ra} {rb})"
  | .ite op x y a b =>
    let rx ← internE x
    let ry ← internE y
    let ra ← internE a
    let rb ← internE b
    internCompound s!"(.ite {fmtCmpOp op} {rx} {ry} {ra} {rb})"
where
  internCompound (exprStr : String) : InternM String := do
    let st ← get
    match st.keyToId.get? exprStr with
    | some idx =>
      modify fun s => { s with counts := s.counts.set! idx (s.counts[idx]! + 1) }
      return s!"@{idx}@"
    | none =>
      let idx := st.idToDef.size
      modify fun s => {
        s with
        keyToId := s.keyToId.insert exprStr idx
        idToDef := s.idToDef.push exprStr
        counts := s.counts.push 1
      }
      return s!"@{idx}@"

private def internAddr (a : Addr) : InternM (Option String × Word) := do
  match a.base with
  | none => return (none, a.off)
  | some b => return (some (← internE b), a.off)

private def internOblig : Oblig → InternM String
  | .valid a w => do
    let (mb, off) ← internAddr a
    let bStr := match mb with | none => "none" | some r => s!"(some {r})"
    return s!".valid ⟨{bStr}, {fmtWord off}⟩ {w}"
  | .align8 b => do
    let rb ← internE b
    return s!".align8 {rb}"
  | .ne a b => do
    let (ma, oa) ← internAddr a
    let (mb, ob) ← internAddr b
    let sa := match ma with | none => "none" | some r => s!"(some {r})"
    let sb := match mb with | none => "none" | some r => s!"(some {r})"
    return s!".ne ⟨{sa}, {fmtWord oa}⟩ ⟨{sb}, {fmtWord ob}⟩"

private def regNames : Array (String × Reg) := #[
  ("r1", .x1), ("r2", .x2), ("r3", .x3), ("r4", .x4), ("r5", .x5),
  ("r6", .x6), ("r7", .x7), ("r8", .x8), ("r9", .x9), ("r10", .x10),
  ("r11", .x11), ("r12", .x12), ("r13", .x13), ("r14", .x14), ("r15", .x15),
  ("r16", .x16), ("r17", .x17), ("r18", .x18), ("r19", .x19), ("r20", .x20),
  ("r21", .x21), ("r22", .x22), ("r23", .x23), ("r24", .x24), ("r25", .x25),
  ("r26", .x26), ("r27", .x27), ("r28", .x28), ("r29", .x29), ("r30", .x30),
  ("r31", .x31)
]

private def isInitReg (r : Reg) : E → Bool
  | .reg r' => Reg.beqN r r'
  | _ => false

/-- Resolve `@idx@` placeholders using `resolved` table. -/
private def substRefs (resolved : Array String) (s : String) : String :=
  let parts := s.splitOn "@"
  let rec go (i : Nat) (acc : String) : List String → String
    | [] => acc
    | p :: ps =>
      if i % 2 == 1 then
        let idx := p.toNat!
        go (i + 1) (acc ++ resolved[idx]!) ps
      else
        go (i + 1) (acc ++ p) ps
  go 0 "" parts

/-- Serialize `r : Result` as a compact DAG-shared Lean expression string,
returning `(leanExpr, dagNodes, letBindings, treeNodes)`. -/
def emitResultDAG (r : Result) : String × Nat × Nat × Nat :=
  let action : InternM (List (String × String) × List String × List String × String) := do
    let fields := r.st.regs.fields.toArray
    let mut regUpdates : List (String × String) := []
    for h : i in [:regNames.size] do
      let (fname, reg) := regNames[i]
      let e := fields.getD i (.reg reg)
      if !isInitReg reg e then
        let re ← internE e
        regUpdates := regUpdates ++ [(fname, re)]
    let mut memStrs : List String := []
    for (k, v) in r.st.mem do
      let (mb, off) ← internAddr k
      let bStr := match mb with | none => "none" | some s => s!"(some {s})"
      let rv ← internE v
      memStrs := memStrs ++ [s!"(⟨{bStr}, {fmtWord off}⟩, {rv})"]
    let mut oblStrs : List String := []
    for o in r.st.obl do
      oblStrs := oblStrs ++ [← internOblig o]
    let rpc ← internE r.pc
    return (regUpdates, memStrs, oblStrs, rpc)
  let ((regUpdates, memStrs, oblStrs, rpc), st) := action.run {}
  let n := st.idToDef.size
  let (resolved, lets) := Id.run do
    let mut res : Array String := Array.mkEmpty n
    let mut letLines : Array String := #[]
    let mut letIdx : Nat := 0
    for i in [:n] do
      let body := substRefs res st.idToDef[i]!
      if st.counts[i]! ≥ 2 then
        let nm := s!"e{letIdx}"
        letIdx := letIdx + 1
        letLines := letLines.push s!"let {nm} : E := {body}"
        res := res.push nm
      else
        res := res.push body
    return (res, letLines)
  let regsExpr :=
    if regUpdates.isEmpty then "RegFile.init"
    else
      let assigns := regUpdates.map fun (f, ref) => s!"{f} := {substRefs resolved ref}"
      "{ RegFile.init with " ++ String.intercalate ", " assigns ++ " }"
  let memExpr := "[" ++ String.intercalate ", " (memStrs.map (substRefs resolved)) ++ "]"
  let oblExpr := "[" ++ String.intercalate ", " (oblStrs.map (substRefs resolved)) ++ "]"
  let pcExpr := substRefs resolved rpc
  let resExpr := s!"⟨⟨{regsExpr}, {memExpr}, {oblExpr}⟩, {pcExpr}, {fmtStop r.stop}, {r.steps}, {r.cycles}⟩"
  let fullExpr :=
    if lets.isEmpty then resExpr
    else String.intercalate "\n" (lets.toList ++ [resExpr])
  (fullExpr, n, lets.size, st.treeNodes)

private def jsonEscape (s : String) : String :=
  let rec go (acc : String) : List Char → String
    | [] => acc
    | '"' :: cs => go (acc ++ "\\\"") cs
    | '\\' :: cs => go (acc ++ "\\\\") cs
    | '\n' :: cs => go (acc ++ "\\n") cs
    | '\r' :: cs => go (acc ++ "\\r") cs
    | '\t' :: cs => go (acc ++ "\\t") cs
    | c :: cs => go (acc.push c) cs
  go "" s.toList

/-- Emit one JSON record line for `generators/MaterializeShrincsBlock.py`. -/
def emitLine (mod id : String) (r : Result) : IO Unit := do
  let (lit, dagNodes, letBindings, treeNodes) := emitResultDAG r
  let bytes := lit.utf8ByteSize
  IO.println s!"SHRINCS_DUMP_JSON \{\"mod\":\"{jsonEscape mod}\",\"id\":\"{jsonEscape id}\",\"bytes\":{bytes},\"dag_nodes\":{dagNodes},\"let_bindings\":{letBindings},\"tree_nodes\":{treeNodes},\"literal\":\"{jsonEscape lit}\"}"

end ShrincsGolfCandidate.M167_2832.Machine.Rv.Emit
