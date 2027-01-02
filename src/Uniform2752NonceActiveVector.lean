import Uniform2752NonceActivePath
import Uniform2752NonceInactiveVector
/-! See NonceCount2752.md. -/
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
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open _root_.Alias29.U2752.Coupled (dest_same)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classify_merge classify_repeat)
open Uniform2752.Reader.PlaceLayers (cls clsK)
attribute [local irreducible] classifyQuery
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query}


open Uniform2754.Calls.Wire (Ring widen)
open Physical (packed)
variable {p : P} (a : Attached d S h sk G) (keep : Keeps G D H)
    (hb : Bank.book ⊆ D) (off : ¬ d.active p)

def ExaminedRank (d : Menu V) (S : Loc → BitVec 256) (h : Hash)
    (p : P) (o : Count.Owner p) (t : Fin 6) (i : Count.Rank p t) :=
  let cells := packets p (ordinaryZeros S h p)
  Count.RankVisits (p := p) (fun r => h (ringQuery r)) (fun j => h (ringQuery (cells j)))
    (MiddleVisit d h) (fun j => d.examined (cells j)) o t i

include a keep hb in
theorem examinedVector {o : Count.Owner p} {t : Fin 6} {i : Count.Rank p t}
    (seen : ExaminedRank d S h p o t i) (k : Fin 8) :
    Count.vectorAt p (Count.physicalZeros sk H p) H o t k i =
      Count.vectorAt p (ordinaryZeros S h p) h o t k i := by
  have z : Count.physicalZeros sk H p = ordinaryZeros S h p := by
    rw [actualZeros a keep hb p,Physical.siteZeros,a.quarter]
    <;> rfl
  rw [z]
  exact Count.visitedRank (p := p) (H := fun r => h (ringQuery r))
    (G := fun r => H (ringQuery r)) (visit := MiddleVisit d h)
    (v := fun j => h (ringQuery (packets p (ordinaryZeros S h p) j)))
    (u := fun j => H (ringQuery (packets p (ordinaryZeros S h p) j)))
    (exam := fun j => d.examined (packets p (ordinaryZeros S h p) j))
    (readMiddle a keep hb) (readExamined a keep hb) seen k

#print axioms examinedVector

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
