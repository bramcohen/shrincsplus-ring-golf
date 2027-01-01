import Lean

namespace Carbon2Replay

open Lean

private def isReplayable (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !ci.isPartial && match ci with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ => true
    | .inductInfo v => v.all.head? == some ci.name
    | _ => false

private def renameRoot : Name → Name
  | .anonymous => .str .anonymous "_C2Replay"
  | .str p s => .str (renameRoot p) s
  | .num p k => .num (renameRoot p) k

private def renameTarget (targetSet : NameSet) (n : Name) : Name :=
  if targetSet.contains n then renameRoot n else n

private partial def rewriteExpr (targetSet inductSet : NameSet) (hasInducts : Bool) (e : Expr) : Expr :=
  if !hasInducts then
    e.replace fun sub =>
      match sub with
      | .const c us =>
        if targetSet.contains c then some (.const (renameRoot c) us) else none
      | _ => none
  else
    e.replace fun sub =>
      match sub with
      | .const c us =>
        if targetSet.contains c then some (.const (renameRoot c) us) else none
      | .proj t idx s =>
        if inductSet.contains t then
          some (.proj (renameRoot t) idx (rewriteExpr targetSet inductSet hasInducts s))
        else
          none
      | _ => none

private def exprUsedConsts (inductList : List Name) (e : Expr) : NameSet :=
  let base := e.getUsedConstantsAsSet
  if inductList.isEmpty then
    base
  else
    inductList.foldl (init := base) fun acc ind =>
      if acc.contains ind then
        acc
      else if (e.find? (fun sub => match sub with | .proj t _ _ => t == ind | _ => false)).isSome then
        acc.insert ind
      else
        acc

private def toRenamedDecl? (targetSet inductSet : NameSet) (hasInducts : Bool)
    (ci : ConstantInfo) : Option Declaration :=
  if !isReplayable ci then
    none
  else
    match ci with
    | .defnInfo v =>
      some <| .defnDecl { v with
        name := renameTarget targetSet v.name
        type := rewriteExpr targetSet inductSet hasInducts v.type
        value := rewriteExpr targetSet inductSet hasInducts v.value
        all := v.all.map (renameTarget targetSet)
      }
    | .thmInfo v =>
      some <| .thmDecl { v with
        name := renameTarget targetSet v.name
        type := rewriteExpr targetSet inductSet hasInducts v.type
        value := rewriteExpr targetSet inductSet hasInducts v.value
        all := v.all.map (renameTarget targetSet)
      }
    | .opaqueInfo v =>
      some <| .opaqueDecl { v with
        name := renameTarget targetSet v.name
        type := rewriteExpr targetSet inductSet hasInducts v.type
        value := rewriteExpr targetSet inductSet hasInducts v.value
        all := v.all.map (renameTarget targetSet)
      }
    | .axiomInfo v =>
      some <| .axiomDecl { v with
        name := renameTarget targetSet v.name
        type := rewriteExpr targetSet inductSet hasInducts v.type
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

private def runAddDecl (origName renamed : Name) (total : Nat) (decl : Declaration)
    (doneNames visitingNames : List Name) : StateRefT ReplayState IO Unit := do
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
    visiting := visitingNames.foldl (fun acc x => acc.erase x) s.visiting
    done := doneNames.foldl (fun acc x => acc.insert x) s.done
    idx := nextIdx
    totalMs := s.totalMs + dt
    totalHb := s.totalHb + dhb
    lastAdded? := some renamed
  }
  IO.eprintln s!"C2_REPLAY {nextIdx}/{total} {origName} ms={dt} hb={dhb}"
  (← IO.getStderr).flush

private partial def visit (targetSet inductSet : NameSet) (inductList : List Name)
    (origMap : Std.HashMap Name ConstantInfo) (total : Nat) (origName : Name) :
    StateRefT ReplayState IO Unit := do
  let hasInducts := !inductList.isEmpty
  let st ← get
  if st.done.contains origName || st.visiting.contains origName then
    return
  let some ci := origMap[origName]? | return
  match ci with
  | .ctorInfo v =>
    if targetSet.contains v.induct then
      visit targetSet inductSet inductList origMap total v.induct
    modify fun s => { s with done := s.done.insert origName }
  | .recInfo v =>
    for indName in v.all do
      if targetSet.contains indName then
        visit targetSet inductSet inductList origMap total indName
    modify fun s => { s with done := s.done.insert origName }
  | .inductInfo info =>
    let allNames := info.all
    modify fun s => { s with
      visiting := allNames.foldl (fun acc x => acc.insert x) s.visiting
    }
    let mut ctorPairs : Array (ConstantInfo × List ConstantInfo) := #[]
    let mut allDone : List Name := allNames
    for oName in allNames do
      let some oCi := origMap[oName]?
        | throw <| IO.userError s!"Carbon2Replay: missing inductive {oName}"
      for dep in exprUsedConsts inductList oCi.type do
        if targetSet.contains dep && !allNames.contains dep then
          visit targetSet inductSet inductList origMap total dep
      let ctorNames := match oCi with
        | .inductInfo iv => iv.ctors
        | _ => []
      let mut ctorCis : List ConstantInfo := []
      for cName in ctorNames do
        let some cCi := origMap[cName]?
          | throw <| IO.userError s!"Carbon2Replay: missing constructor {cName}"
        for dep in exprUsedConsts inductList cCi.type do
          if targetSet.contains dep && !allNames.contains dep then
            visit targetSet inductSet inductList origMap total dep
        ctorCis := ctorCis ++ [cCi]
        allDone := cName :: allDone
      allDone := Name.mkStr oName "rec" :: allDone
      ctorPairs := ctorPairs.push (oCi, ctorCis)
    let types : List InductiveType := ctorPairs.toList.map fun (oCi, ctors) =>
      { name := renameTarget targetSet oCi.name
        type := rewriteExpr targetSet inductSet hasInducts oCi.type
        ctors := ctors.map fun cCi =>
          { name := renameTarget targetSet cCi.name
            type := rewriteExpr targetSet inductSet hasInducts cCi.type } }
    let decl := Declaration.inductDecl info.levelParams info.numParams types false
    let headName := allNames.headD origName
    runAddDecl headName (renameTarget targetSet headName) total decl allDone allNames
  | _ =>
    modify fun s => { s with visiting := s.visiting.insert origName }
    let mut deps := exprUsedConsts inductList ci.type
    if let some val := ci.value? (allowOpaque := true) then
      for d in exprUsedConsts inductList val do
        deps := deps.insert d
    for dep in deps do
      if targetSet.contains dep then
        visit targetSet inductSet inductList origMap total dep
    if let some decl := toRenamedDecl? targetSet inductSet hasInducts ci then
      runAddDecl origName (renameTarget targetSet origName) total decl [origName] [origName]
    else
      modify fun s => { s with
        visiting := s.visiting.erase origName
        done := s.done.insert origName
      }

def replayModules (mods : Array Name) : CoreM Unit := do
  let env ← getEnv
  let mut targetSet : NameSet := {}
  let mut inductSet : NameSet := {}
  let mut inductList : List Name := []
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
        match ci with
        | .inductInfo _ =>
          inductSet := inductSet.insert ci.name
          inductList := ci.name :: inductList
        | _ => pure ()
  let count := roots.foldl (init := 0) fun acc n =>
    match origMap[n]? with
    | some ci => if isReplayable ci then acc + 1 else acc
    | none => acc
  let modList := ", ".intercalate (mods.toList.map toString)
  IO.eprintln s!"C2_REPLAY_START mods=[{modList}] target_decls={count}"
  (← IO.getStderr).flush
  let act : StateRefT ReplayState IO Unit := do
    for n in roots do
      visit targetSet inductSet inductList origMap count n
  let (_, st) ← act.run { kenv := env.toKernelEnv }
  let lastLive := match st.lastAdded? with
    | some n => (st.kenv.find? n).isSome
    | none => true
  let summary := s!"C2_REPLAY_DONE decls={st.idx}/{count} total_ms={st.totalMs} total_hb={st.totalHb} kenv_live={lastLive}"
  IO.eprintln summary
  (← IO.getStderr).flush
  IO.println summary

end Carbon2Replay
