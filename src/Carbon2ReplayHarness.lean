import Lean

namespace Carbon2Replay

open Lean

private def isReplayable (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !ci.isPartial && match ci with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ => true
    | _ => false

private def renameTarget (targetSet : NameSet) (n : Name) : Name :=
  if targetSet.contains n then Name.mkStr n "_c2replay" else n

private def rewriteExpr (targetSet : NameSet) (e : Expr) : Expr :=
  e.replace fun sub =>
    match sub with
    | .const c us =>
      if targetSet.contains c then some (.const (Name.mkStr c "_c2replay") us) else none
    | _ => none

private def toRenamedDecl? (targetSet : NameSet) (ci : ConstantInfo) : Option Declaration :=
  if !isReplayable ci then
    none
  else
    match ci with
    | .defnInfo v =>
      some <| .defnDecl { v with
        name := renameTarget targetSet v.name
        type := rewriteExpr targetSet v.type
        value := rewriteExpr targetSet v.value
        all := v.all.map (renameTarget targetSet)
      }
    | .thmInfo v =>
      some <| .thmDecl { v with
        name := renameTarget targetSet v.name
        type := rewriteExpr targetSet v.type
        value := rewriteExpr targetSet v.value
        all := v.all.map (renameTarget targetSet)
      }
    | .opaqueInfo v =>
      some <| .opaqueDecl { v with
        name := renameTarget targetSet v.name
        type := rewriteExpr targetSet v.type
        value := rewriteExpr targetSet v.value
        all := v.all.map (renameTarget targetSet)
      }
    | .axiomInfo v =>
      some <| .axiomDecl { v with
        name := renameTarget targetSet v.name
        type := rewriteExpr targetSet v.type
      }
    | _ => none

private structure ReplayState where
  kenv : Kernel.Environment
  done : NameSet := {}
  visiting : NameSet := {}
  idx : Nat := 0
  totalMs : Nat := 0
  totalHb : Nat := 0
  lastAdded? : Option Name := none

private partial def visit (targetSet : NameSet) (origMap : Std.HashMap Name ConstantInfo)
    (total : Nat) (origName : Name) : StateRefT ReplayState IO Unit := do
  let st ← get
  if st.done.contains origName || st.visiting.contains origName then
    return
  let some ci := origMap[origName]? | return
  modify fun s => { s with visiting := s.visiting.insert origName }
  for dep in ci.getUsedConstantsAsSet do
    if targetSet.contains dep then
      visit targetSet origMap total dep
  if let some decl := toRenamedDecl? targetSet ci then
    let renamed := renameTarget targetSet origName
    let t0 ← IO.monoMsNow
    let hb0 ← IO.getNumHeartbeats
    let kenv := (← get).kenv
    let kenv' ← match kenv.addDeclCore 0 0 decl (cancelTk? := none) with
      | .ok env' => pure env'
      | .error ex =>
        let msg ← (ex.toMessageData {}).toString
        throw <| IO.userError s!"kernel replay failed on {origName}: {msg}"
    let t1 ← IO.monoMsNow
    let hb1 ← IO.getNumHeartbeats
    let dt := t1 - t0
    let dhb := hb1 - hb0
    let nextIdx := (← get).idx + 1
    modify fun s => { s with
      kenv := kenv'
      visiting := s.visiting.erase origName
      done := s.done.insert origName
      idx := nextIdx
      totalMs := s.totalMs + dt
      totalHb := s.totalHb + dhb
      lastAdded? := some renamed
    }
    IO.eprintln s!"C2_REPLAY {nextIdx}/{total} {origName} ms={dt} hb={dhb}"
    (← IO.getStderr).flush
  else
    modify fun s => { s with
      visiting := s.visiting.erase origName
      done := s.done.insert origName
    }

def replayModules (mods : Array Name) : CoreM Unit := do
  let env ← getEnv
  let mut targetSet : NameSet := {}
  let mut origMap : Std.HashMap Name ConstantInfo := {}
  let mut roots : Array Name := #[]
  for modName in mods do
    let some modIdx := env.getModuleIdx? modName
      | throwError s!"Carbon2Replay: module {modName} is not imported"
    let mdata := env.header.moduleData[modIdx.toNat]!
    for ci in mdata.constants do
      if !ci.isUnsafe && !ci.isPartial then
        targetSet := targetSet.insert ci.name
        origMap := origMap.insert ci.name ci
        roots := roots.push ci.name
  let count := roots.foldl (init := 0) fun acc n =>
    match origMap[n]? with
    | some ci => if isReplayable ci then acc + 1 else acc
    | none => acc
  let modList := ", ".intercalate (mods.toList.map toString)
  IO.eprintln s!"C2_REPLAY_START mods=[{modList}] target_decls={count}"
  (← IO.getStderr).flush
  let act : StateRefT ReplayState IO Unit := do
    for n in roots do
      visit targetSet origMap count n
  let (_, st) ← act.run { kenv := env.toKernelEnv }
  let lastLive := match st.lastAdded? with
    | some n => (st.kenv.find? n).isSome
    | none => true
  let summary := s!"C2_REPLAY_DONE decls={st.idx}/{count} total_ms={st.totalMs} total_hb={st.totalHb} kenv_live={lastLive}"
  IO.eprintln summary
  (← IO.getStderr).flush
  IO.println summary

end Carbon2Replay
