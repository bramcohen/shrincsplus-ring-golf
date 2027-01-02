import Uniform2752NonceTopLeaves

/-! Recover the normalized HT3 leaf values from the true packet trace. See NonceCount2752.md. -/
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

include a hb in
/-- Compare the mixed hashes at a scheduled read using an auxiliary completion. -/
theorem mixed_agrees_off_free
    (pack : d.chainPacket = (UpperWalk.undo r h D).packet hb)
    (g : Hash)
    (agree : ∀ x ∈ D, x ∉ freeP G.fams G.Δ G.sk → g x = h x)
    (q : Query) (mem : q ∈ queryList (mixed r h) (allTrees 0)) :
    mixed r h q = mixed r g q := by
  cases ck : cls q with
  | none => simp [mixed, UpperWalk.mix, ck]
  | some k =>
    have inD : q ∈ D := hb (UpperWalk.bank (UpperWalk.step ck))
    have same : g q = h q := by
      by_cases free : q ∈ freeP G.fams G.Δ G.sk
      · let H' : Hash := fun x => if x ∈ freeP G.fams G.Δ G.sk then g x else G.T x
        have complete : Keeps G D H' := by
          intro x _ hx
          exact if_neg hx
        have packet : d.chainPacket = UpperWalk.packet 0 (mixed r h) :=
          pack.trans (UpperWalk.recover (UpperWalk.undo r h D) hb h
            (fun u k tag _ => UpperWalk.undoPlaced r h hb u k tag))
        have fixed : d.chainPacket q = q := (congrFun packet q).trans
          (UpperWalk.fixed 0 _ q mem ck)
        have ch : (d.upper h).chain q := by
          change (cls q).isSome = true
          rw [ck]
          rfl
        have upper : (Physical.actualUpper d.keep).mem q := .inl ch
        have atq : H' q = g q := if_pos free
        refine atq.symm.trans (upperRead a complete q inD
          ((Physical.mem_upper _ (d.rawUpper h) q).mpr upper) ?_)
        rw [UData.Presc, if_pos ch]
        exact fixed.symm
      · exact agree q inD free
    simp [mixed, UpperWalk.mix, ck, same]

#print axioms evalList
#print axioms firstTree
#print axioms trueLeaf
#print axioms mixed_agrees_off_free


end TopReplay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
