import Uniform2752NoncePoolComplete

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)

section
open _root_.Alias29.U2754.Images
open _root_.Alias29.Images.FieldTree (coefsM grpCalls nGrps wirePrfHt seqM)
open _root_.Alias29.Images.Tree (seed128 htN)
open _root_.Alias29.Contest (hQuery)
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program (queryList_cons queryList_bind)
open Uniform2752.CountScreen (layer)
attribute [local irreducible] Bank.book allTrees total

namespace TopReplay

theorem widthAt (c : ℕ) : widthL 3 c = Top.width c := by
  simp [widthL,Top.width]

theorem pairAt (c st : ℕ) (es : List Node) (lo : 13 ≤ c) (hi : c < 22) :
    pairL 3 c st es = Top.foldPair es (c-13) (41-st) := by
  let i : Fin 9 := ⟨c-13,by omega⟩
  have w : widthL 3 c = 43 := by rw [widthAt,Top.width,if_neg (by omega)]
  have ix : (⟨(c - plainL 3) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = i :=
    Fin.ext (Nat.mod_eq_of_lt (show c-13 < 9 by omega))
  have sched : Top.visits (c-13) (41-st) = (layer 3).schedule i (41-st) :=
    Top.visits_eq i ⟨41-st,by omega⟩
  have pad (p : ℕ) : (p < (layer 3).pairs ∧ (layer 3).plain ≤ 2*p+1) ↔ p = 6 := by
    change (p < 7 ∧ 13 ≤ 2*p+1) ↔ p = 6
    omega
  rw [pairL,ix,w,Top.foldPair,sched]
  unfold VerifyChains.Fold.fromList VerifyChains.Fold.table
  simp only [pad]
  rfl

theorem stepAt (lf c st : ℕ) (es : List Node) (x : Node) (hc : c < 22) :
    Top.stepQuery lf c st es x = stepL 3 0 lf c st es x := by
  unfold Top.stepQuery stepL
  rw [show plainL 3 = 13 from rfl]
  by_cases h : c < 13
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,pairAt c st es (by omega) hc]

#print axioms widthAt
#print axioms pairAt
#print axioms stepAt


end TopReplay

namespace TopReplay

def mixed (r : RawTable) (H : Hash) := UpperWalk.mix (UpperWalk.rawRef r) H

def CoeffAt (sk : SecretKey) (r : RawTable) (H : Hash) :=
  ∀ b, H (request (seed128 sk) b) = scatter r b

theorem seedEq (sk : SecretKey) : seed128 sk = installationSeed sk := by
  apply BitVec.eq_of_toNat_eq
  rw [installationSeed_ok,seed128,BitVec.extractLsb'_toNat]
  have lt : sk.toNat / 2^128 < 2^128 := by have := sk.isLt; omega
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt lt]

variable {sk : SecretKey} {r : RawTable} {H : Hash} (atC : CoeffAt sk r H)
include atC

theorem groupWord {g j : ℕ} (hg : g < nGrps 3) (hj : j < grpCalls 3 g) :
    H (wirePrfHt 3 0 g j (seed128 sk)) =
      mixed r H (wirePrfHt 3 0 g j (seed128 0)) := by
  let b : Address := ⟨⟨3,⟨0,by decide⟩,⟨g,hg⟩⟩,⟨j,hj⟩⟩
  have off : cls (request (seed128 0) b) = none :=
    cls_prfL false 3 0 g j (seed128 0)
  change H (request (seed128 sk) b) = mixed r H (request (seed128 0) b)
  rw [atC,mixed,UpperWalk.mix,off]
  exact (UpperWalk.rawAt r b).symm

theorem groupSeq {g : ℕ} (hg : g < nGrps 3) :
    ∀ n j, j+n ≤ grpCalls 3 g →
    evalWithAnswerFn H (seqM (fun i => hQuery (wirePrfHt 3 0 g i (seed128 sk))) n j) =
    evalWithAnswerFn (mixed r H)
      (seqM (fun i => hQuery (wirePrfHt 3 0 g i (seed128 0))) n j) := by
  intro n
  induction n with
  | zero => intro j _; rfl
  | succ n ih =>
    intro j le
    simp only [seqM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    have eq : evalWithAnswerFn H (hQuery (wirePrfHt 3 0 g j (seed128 sk))) =
        evalWithAnswerFn (mixed r H) (hQuery (wirePrfHt 3 0 g j (seed128 0))) :=
      groupWord atC hg (by omega)
    rw [eq]
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,ih (j+1) (by omega)]

theorem groupEval {g : ℕ} (hg : g < nGrps 3) :
    evalWithAnswerFn H (coefsM (seed128 sk) 3 0 g) =
      evalWithAnswerFn (mixed r H) (coefsM (seed128 0) 3 0 g) := by
  unfold coefsM
  simp only [evalWithAnswerFn_bind,groupSeq atC hg (grpCalls 3 g) 0 (by omega),
    evalWithAnswerFn_pure]

#print axioms seedEq
#print axioms groupWord
#print axioms groupSeq
#print axioms groupEval


end TopReplay

namespace TopReplay

variable (H : Hash) (r : RawTable) (lf : ℕ) (hf : lf < 412)
include hf in
theorem stepAnswer (c st : ℕ) (es : List Node) (x : Node)
    (hc : c < 22) (hs : st+1 < Top.width c) :
    evalWithAnswerFn H (hQuery (Top.stepQuery lf c st es x)) =
    evalWithAnswerFn (mixed r H) (hQuery (stepL 3 0 lf c st es x)) := by
  have tag := cls_step 3 0 lf c st es x (by decide) (by decide) hf hc
    (by rw [widthAt]; exact hs)
  rw [stepAt lf c st es x hc]
  change H (stepL 3 0 lf c st es x) = mixed r H (stepL 3 0 lf c st es x)
  rw [mixed,UpperWalk.mix,tag]
  rfl

include hf in
theorem chainEval (c : ℕ) (es : List Node) (hc : c < 22) :
    ∀ n st x, st+n < Top.width c →
      evalWithAnswerFn H (Top.chain lf c es st n x) =
      evalWithAnswerFn (mixed r H) (chainL 3 0 lf c es st n x) := by
  intro n
  induction n with
  | zero => intro st x _; rfl
  | succ n ih =>
    intro st x hs
    simp only [Top.chain,chainL,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    rw [stepAnswer H r lf hf c st es x hc (by omega),ih (st+1) _ (by omega)]

include hf in
theorem chainsEval (co : List ℕ) :
    ∀ n c es, c+n ≤ 22 →
      evalWithAnswerFn H (Top.chains lf co n c es) =
      evalWithAnswerFn (mixed r H) (chainsLs 3 0 lf co n c es) := by
  intro n
  induction n with
  | zero => intro c es _; rfl
  | succ n ih =>
    intro c es hc
    have pos : 0 < Top.width c := by unfold Top.width; split <;> omega
    simp only [Top.chains,chainsLs,evalWithAnswerFn_bind,evalWithAnswerFn_pure,widthAt]
    rw [chainEval H r lf hf c es (by omega) _ 0 _ (by omega),ih (c+1) _ (by omega)]

variable {H r} {sk : SecretKey} (atC : CoeffAt sk r H)
include atC
theorem refreshEval (i : ℕ) (hi : i < 412) (co : List ℕ) :
    evalWithAnswerFn H (Top.refresh sk i co) =
      evalWithAnswerFn (mixed r H) (refreshL 0 3 0 i co) := by
  unfold Top.refresh refreshL
  split
  · exact groupEval atC (by change i/12 < 35; omega)
  · rfl

theorem walkEval : ∀ n i co, i+n ≤ 412 →
    evalWithAnswerFn H (Top.walk sk n i co) =
      evalWithAnswerFn (mixed r H) (walkL 0 3 0 n i co) := by
  intro n
  induction n with
  | zero => intro i co _; rfl
  | succ n ih =>
    intro i co hi
    simp only [Top.walk,walkL,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    have leaf (v : List ℕ) : evalWithAnswerFn H (Top.leafMarks i v) =
        evalWithAnswerFn (mixed r H) (leafL 3 0 i v) :=
      chainsEval H r i (by omega) v 22 0 [] le_rfl
    rw [refreshEval atC i (by omega) co,leaf,ih (i+1) _ (by omega)]

theorem leavesEval : evalWithAnswerFn H (Top.leaves sk) =
    evalWithAnswerFn (mixed r H) (layerLeaves 0 3 0) :=
  walkEval atC 412 0 [] le_rfl

#print axioms stepAnswer
#print axioms chainEval
#print axioms chainsEval
#print axioms refreshEval
#print axioms walkEval
#print axioms leavesEval


end TopReplay

namespace TopReplay

theorem evalList {α : Type} (f : OracleComp HashSpec α) (x y : Hash)
    (same : ∀ q ∈ queryList x f, x q = y q) :
    evalWithAnswerFn x f = evalWithAnswerFn y f := by
  induction f using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    rw [queryList_cons] at same
    change evalWithAnswerFn x (k (x q)) = evalWithAnswerFn y (k (y q))
    rw [← same q (by simp)]
    exact ih (x q) (fun u hu => same u (List.mem_cons_of_mem _ hu))

theorem firstTree (x : Hash) (q : Query) (mem : q ∈ queryList x (layerLeaves 0 3 0)) :
    q ∈ queryList x (allTrees 0) := by
  unfold allTrees
  rw [queryList_bind]
  apply List.mem_append.mpr
  left
  rw [show treesL 3 = 1 from rfl,treeSeq,queryList_bind]
  exact List.mem_append.mpr (.inl mem)

variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query} {r : RawTable}
    (a : Attached d S h sk G) (keep : Keeps G D H) (hb : Bank.book ⊆ D)

include a keep hb in
theorem trueLeaf (atC : CoeffAt sk r H)
    (pack : d.chainPacket = (UpperWalk.undo r h D).packet hb) :
    evalWithAnswerFn H (Top.leaves sk) =
      evalWithAnswerFn (mixed r h) (layerLeaves 0 3 0) := by
  rw [leavesEval atC]
  symm
  apply evalList
  intro q mem
  have packet : d.chainPacket = UpperWalk.packet 0 (mixed r h) :=
    pack.trans (UpperWalk.recover (UpperWalk.undo r h D) hb h
      (fun u k tag _ => UpperWalk.undoPlaced r h hb u k tag))
  unfold mixed UpperWalk.mix
  cases ck : cls q with
  | none => rfl
  | some k =>
    have fixed : d.chainPacket q = q := (congrFun packet q).trans
      (UpperWalk.fixed 0 _ q (firstTree _ _ mem) ck)
    have ch : (d.upper h).chain q := by
      change (cls q).isSome = true
      rw [ck]
      rfl
    have m : (Physical.actualUpper d.keep).mem q := .inl ch
    change h q = H q
    symm
    refine upperRead a keep q (hb (UpperWalk.bank (UpperWalk.step ck)))
      ((Physical.mem_upper _ (d.rawUpper h) q).mpr m) ?_
    rw [UData.Presc,if_pos ch]
    exact fixed.symm

#print axioms evalList
#print axioms firstTree
#print axioms trueLeaf


end TopReplay

namespace TopReplay

open _root_.Alias29.U2752.PacketClassifier (classifyQuery classifyWords classify_mk)
open _root_.Alias29.Images.FieldTree (wireCircuit TAG_CIRCUIT hiMaskOf)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Uniform2752.KeyTreeSep (QAll)
attribute [local semireducible] QAll

def TreeCall (q : Query) := Physical.treeKind (classifyQuery q) ∧ cls q = none

theorem treeHeader (w v : ℕ) (tag : w % 256 = 0) (lev : w / 4096 % 16 = 3)
    (kind : w / 256 % 16 = 1 ∨ w / 256 % 16 = 2) :
    Physical.treeKind (classifyWords w v) ∧ clsK (classifyWords w v) = none := by
  rcases kind with hk|hk <;> simp [classifyWords,tag,lev,hk] <;>
    split_ifs <;> exact ⟨trivial,rfl⟩

theorem treeMk (w : ℕ → BitVec 64) (tag : (w 0).toNat % 256 = 0)
    (lev : (w 0).toNat / 4096 % 16 = 3)
    (kind : (w 0).toNat / 256 % 16 = 1 ∨ (w 0).toNat / 256 % 16 = 2) :
    TreeCall (mkQuery 1 (by decide) w) := by
  have ne : (w 0).toNat ≠ 3 := by omega
  unfold TreeCall cls
  rw [classify_mk w ne]
  exact treeHeader _ _ tag lev kind

theorem treeCircuit (k w j i st : ℕ) (ns : List Node) (kind : k = 1 ∨ k = 2) :
    TreeCall (wireCircuit 1 (by decide) k 3 w j i st ns) := by
  obtain ⟨tag,hk,lev,_⟩ := Top.packHdr0_fields TAG_CIRCUIT k 3 j i st (hiMaskOf ns)
  unfold wireCircuit
  apply treeMk <;> simp only [if_true]
  · exact tag
  · exact lev
  · rw [hk]
    omega

theorem scanTags : Top.ScanQueries TreeCall :=
  ⟨fun _ _ _ => treeCircuit 1 _ _ _ _ _ (.inl rfl),
   fun _ _ _ => treeCircuit 2 _ _ _ _ _ (.inr rfl)⟩

theorem treeList {α : Type} (f : OracleComp HashSpec α) (h : Hash)
    (ok : QAll TreeCall f) : ∀ q ∈ queryList h f, TreeCall q := by
  induction f using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change TreeCall q ∧ ∀ x, QAll TreeCall (k x) at ok
    rw [queryList_cons]
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ok.1
    · exact ih (h q) (ok.2 _) r hr

#print axioms treeHeader
#print axioms treeMk
#print axioms treeCircuit
#print axioms scanTags
#print axioms treeList


end TopReplay

namespace TopReplay

def scan (r : RawTable) (h : Hash) :=
  Top.scanFull.run (Top.triples (evalWithAnswerFn (mixed r h) (layerLeaves 0 3 0)))

def normalized (r : RawTable) (h : Hash) : Option (Node × Node) :=
  (evalWithAnswerFn h (scan r h)).map Top.scanFull.pair

def keptScan (r : RawTable) (h : Hash) (q : Query) := q ∈ queryList h (scan r h)

variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query} {r : RawTable}
    (a : Attached d S h sk G) (keep : Keeps G D H) (hb : Bank.book ⊆ D)

include a keep hb in
theorem scanRead (held : ∀ q, keptScan r h q → d.keep q ∧ d.fixed q)
    (q : Query) (mem : keptScan r h q) : H q = h q := by
  have kind := treeList (scan r h) h (Top.scan_queries scanTags _) q mem
  have m : (Physical.actualUpper d.keep).mem q := .inr ⟨(held q mem).1,.inl kind.1⟩
  refine upperRead a keep q (hb (Bank.included ((Physical.actualUpper d.keep).header q m).1))
    ((Physical.mem_upper _ (d.rawUpper h) q).mpr m) ?_
  have nc : ¬ (d.upper h).chain q := by
    change ¬ (cls q).isSome = true
    rw [kind.2]
    decide
  rw [UData.Presc,if_neg nc]
  exact (held q mem).2

include a keep hb in
theorem optional (atC : CoeffAt sk r H)
    (pack : d.chainPacket = (UpperWalk.undo r h D).packet hb)
    (held : ∀ q, keptScan r h q → d.keep q ∧ d.fixed q) :
    evalWithAnswerFn H (Top.root Top.scanFull sk) = normalized r h := by
  have same := evalList (scan r h) h H (fun q mem => (scanRead a keep hb held q mem).symm)
  rw [Top.root,evalWithAnswerFn_bind,evalWithAnswerFn_map,trueLeaf a keep hb atC pack]
  exact congrArg (Option.map Top.scanFull.pair) same.symm

theorem lowBits {p : Node × Node} (yes : normalized r h = some p) :
    p.1.toNat % 2^120 % 2^19 = p.2.toNat % 2^120 % 2^19 := by
  unfold normalized at yes
  cases e : evalWithAnswerFn h (scan r h) with
  | none => rw [e] at yes; contradiction
  | some pair =>
    obtain ⟨x,y⟩ := pair
    rw [e,Option.map_some] at yes
    have eq := Option.some.inj yes
    subst p
    exact Top.fullPass_agree h (Top.triples (evalWithAnswerFn (mixed r h) (layerLeaves 0 3 0))) e

theorem noZeroOne : normalized r h ≠ some (0,1) := by
  intro yes
  exact (by decide : ¬ (0 : Node).toNat % 2^120 % 2^19 =
    (1 : Node).toNat % 2^120 % 2^19) (lowBits yes)

#print axioms scanRead
#print axioms optional
#print axioms lowBits
#print axioms noZeroOne


end TopReplay
end

section
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


theorem installedCoeff (ω : {w // (installedDraw rows Q sites back).usable w}) (i j : Half) :
    TopReplay.CoeffAt (key i j) (indexAt rows Q sites back ω).val.2.1.1
      (extend D ∅ ((installedDraw rows Q sites back).lastTable ω.val i j)) := by
  let sk := key i j
  let r := (indexAt rows Q sites back ω).val.2.1.1
  let z := (installedDraw rows Q sites back).lastTable ω.val i j
  have eq : z ∘ select (installationSeed sk) D (sites sk) = scatter r := by
    apply gather_bij.1
    exact (installedRaw rows Q sites back ω i j).trans
      ((Equiv.ofBijective gather gather_bij).apply_symm_apply r).symm
  intro b
  rw [TopReplay.seedEq]
  simp only [extend,dif_pos (sites (key i j) b)]
  exact congrFun eq b

def memberScan (t : Member F T a D R) :=
  TopReplay.normalized t.val.2.1.1 (ordinaryHash t)

def scanInput (t : Member F T a D R) : SignedRow Supplier.Var :=
  let m := rows t
  let held := TopReplay.keptScan t.val.2.1.1 (ordinaryHash t)
  {m with signing := {m.signing with pair := (memberScan t).getD (0,0)},
          input := {m.input with keep := fun q => m.input.keep q ∨ held q,
                                 fixed := fun q => m.input.fixed q ∨ held q}}

abbrev scanRows := poolRows (scanInput rows) rules hb

theorem scanOptional (ω : {w // (installedDraw (scanRows rows rules hb) Q sites back).usable w})
    (i j : Half) :
    evalWithAnswerFn (extend D ∅ ((installedDraw (scanRows rows rules hb) Q sites back).lastTable
      ω.val i j)) (Top.root Top.scanFull (key i j)) =
      memberScan (indexAt (scanRows rows rules hb) Q sites back ω) := by
  let rs := scanRows rows rules hb
  let t := indexAt rs Q sites back ω
  let B := installedDraw rs Q sites back
  have a : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      (key i j) (B.gate ω i j) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω i j
  exact TopReplay.optional a (lastKeeps B ω i j) hb
    (installedCoeff rs Q sites back ω i j) rfl
    (fun _ mem => ⟨.inl (.inr mem),.inl (.inr mem)⟩)

theorem scanOfMembers
    (ω : {w // (installedDraw (scanRows rows rules hb) Q sites back).usable w}) (i j : Half) :
    scanAt (scanRows rows rules hb) Q sites back ω i j := by
  exact congrArg (fun x : Option (Node × Node) => x.getD (0,0))
    (scanOptional rows rules hb Q sites back ω i j)

#print axioms installedCoeff
#print axioms scanOptional
#print axioms scanOfMembers
end SignedRow

namespace SignedRow
open PopulationScope
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] [Nonempty R]
    {keys : ProbComp J} (Q : ℕ)
    (rows : Member F T a (domain a Q) R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)


abbrev scanned := scopedRows Q (scanInput rows) rules

theorem scannedPopulation (rep : T.Represents keys)
    (room : Room (scanned Q rows rules) Q (sites a Q)) (traceOK : TraceReady rows) :
    ∃ (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) → Half → Half → Tables (domain a Q))
      (u : PoolReadout (installedDraw (scanned Q rows rules) Q (sites a Q) b)
        a (sites a Q) (Replicas (scanned Q rows rules) Q (sites a Q))),
      PriorEvidence (scanned Q rows rules) Q (sites a Q) b (trials a Q) →
      PoolBounds (scanInput rows) rules (bank a Q) Q (sites a Q) b (trials a Q) u := by
  obtain ⟨b,u,give⟩ := completePopulation Q (scanInput rows) rules rep room traceOK
  exact ⟨b,u,give (scanOfMembers rows rules (bank a Q) Q (sites a Q) b)⟩

#print axioms scannedPopulation
end SignedRow
end

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
