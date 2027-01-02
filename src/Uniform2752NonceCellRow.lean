import Uniform2752NonceRecords
import SignLogOwnerCell2752
import SignLogTarget2752

/-! Identify all PM deletion addresses on the installed image. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf OracleComp
open Alias29.U2752.MaskClasses (row2752)
open Alias29.U2752.SignerLog.Scan.TargetStages (permitted addr belongs ownRows visit)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom)
open Uniform2752.KeyTreeSep (QAll)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

theorem packetRow (p : P) (z : Zeros p) (j : Nonces p) :
    row2752 (ringQuery (packets p z j)) = some (.leaf p) :=
  Atom.row p (.ring 1 (siteIndex p j.1) 7 j.2 (z j.1).1 (z j.1).2)

def Away (p : P) (q : Query) := row2752 q ≠ some (.leaf p)

theorem awayStage {p : P} {u : Addr} {α : Type} {x : OracleComp HashSpec α}
    (ne : Addr.leaf p ≠ u) (guard : QAll (permitted u) x) : QAll (Away p) x :=
  Alias29.U2752.SignerLog.Scan.TargetStages.mono (P := permitted u)
    (fun _ h eq => ne (h.2 _ eq)) guard

theorem awayVisit {p r : P} (ne : p ≠ r) (sk : SecretKey) (m : Message)
    (sa : Alias29.Contest.SaltWire.Salt) (a : BitVec 256) :
    QAll (Away p) (visit sk m sa a r) := by
  refine Alias29.U2752.SignerLog.Scan.TargetStages.mono (P := belongs r) ?_
    (ownRows sk m sa a r)
  intro q own eq
  obtain ⟨j,h⟩ := own _ eq
  fin_cases j
  · exact ne (Addr.leaf.inj h)
  · cases h
  · cases h
  · cases h

#print axioms packetRow
#print axioms awayStage
#print axioms awayVisit
end Uniform2752.Reader.PM
