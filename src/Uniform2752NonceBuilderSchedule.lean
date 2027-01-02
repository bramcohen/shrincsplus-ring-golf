import Uniform2752NonceSelectedLower
import Uniform2752NonceBuilderInputs

/-! See ReaderBuilderBoundary2752. -/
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
open Uniform2752.Reader.PlaceLayers
attribute [local irreducible] Bank.book allTrees total

namespace TopReplay

def Scheduled (r : RawTable) (H h : Hash) : Prop :=
  ∀ q, q ∈ queryList (mixed r H) (allTrees 0) →
    ∀ i, cls q = some i → h q = H q

variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query} {r : RawTable}
    (a : Attached d S h sk G) (keep : Keeps G D H) (hb : Bank.book ⊆ D)

include a keep hb in
theorem scheduled (pack : d.chainPacket = (UpperWalk.undo r h D).packet hb) :
    Scheduled r h H := by
  intro q mem k ck
  have packet : d.chainPacket = UpperWalk.packet 0 (mixed r h) :=
    pack.trans (UpperWalk.recover (UpperWalk.undo r h D) hb h
      (fun u k tag _ => UpperWalk.undoPlaced r h hb u k tag))
  have fixed : d.chainPacket q = q := (congrFun packet q).trans
    (UpperWalk.fixed 0 _ q mem ck)
  have ch : (d.upper h).chain q := by
    change (cls q).isSome = true
    rw [ck]
    rfl
  have m : (Physical.actualUpper d.keep).mem q := .inl ch
  refine upperRead a keep q (hb (UpperWalk.bank (UpperWalk.step ck)))
    ((Physical.mem_upper _ (d.rawUpper h) q).mpr m) ?_
  rw [UData.Presc,if_pos ch]
  exact fixed.symm

#print axioms scheduled
end TopReplay

namespace ReturnChoice.Source
theorem Reached.builderSetup {V : Type} {D : Finset Query} {s : Source V}
    {w : Trial Empty} {m : Message} {z : Signature size} (a : s.Reached D w m z)
    (hb : Bank.book ⊆ D)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb) :
    TopReplay.CoeffAt w.sk s.raw w.h ∧ TopReplay.Scheduled s.raw s.hash w.h := by
  obtain ⟨_,_,c,_,_,_,_,_,attach,_,keep⟩ := a.fit
  exact ⟨c,TopReplay.scheduled attach keep hb pack⟩

#print axioms Reached.builderSetup
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
