import Uniform2752NonceTopKind

/-! Transfer the optional normalized HT3 scan result to every installed column. See NonceCount2752.md. -/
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

open _root_.Alias29.U2754.Images
open _root_.Alias29.Images.FieldTree (coefsM grpCalls nGrps wirePrfHt seqM)
open _root_.Alias29.Images.Tree (seed128 htN)
open _root_.Alias29.Contest (hQuery)
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program (queryList_cons queryList_bind)
open Uniform2752.CountScreen (layer)
attribute [local irreducible] Bank.book allTrees total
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

include a hb in
/-- Read the retained scan through a completion of the modified table. -/
theorem scanRead_of_agrees_off_free
    (held : ∀ q, keptScan r h q → d.keep q ∧ d.fixed q)
    (g : Hash)
    (agree : ∀ x ∈ D, x ∉ freeP G.fams G.Δ G.sk → g x = h x)
    (q : Query) (mem : keptScan r h q) : g q = h q := by
  let H' : Hash := fun x => if x ∈ freeP G.fams G.Δ G.sk then g x else G.T x
  have complete : Keeps G D H' := by
    intro x _ hx
    exact if_neg hx
  by_cases free : q ∈ freeP G.fams G.Δ G.sk
  · have same : H' q = g q := if_pos free
    exact same.symm.trans (scanRead a complete hb held q mem)
  · have kind := treeList (scan r h) h (Top.scan_queries scanTags _) q mem
    have upper : (Physical.actualUpper d.keep).mem q :=
      .inr ⟨(held q mem).1,.inl kind.1⟩
    exact agree q (hb (Bank.included ((Physical.actualUpper d.keep).header q upper).1)) free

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
#print axioms scanRead_of_agrees_off_free
#print axioms optional
#print axioms lowBits
#print axioms noZeroOne


end TopReplay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
