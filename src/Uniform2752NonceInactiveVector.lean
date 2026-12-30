import Uniform2752NonceLeafVector
import Uniform2752NonceInactiveRead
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

def RecordsLeaf (d : Menu V) (p : P) :=
  ∀ r : Ring, r.p = widen (packed p) → (r.row = 0 ∨ r.degree.val < 7) → d.recorded (ringQuery r)

include off in
theorem inRecord (S : Loc → BitVec 256) (h : Hash) (r : Ring)
    (pos : r.p = widen (packed p)) (low : r.row = 0 ∨ r.degree.val < 7) :
    ringQuery r ∈ (d.R S h).cells := by
  apply (Physical.mem_recorded (d.Q S h) (d.M h) (d.rawR h) _).mpr
  refine ⟨⟨p,Physical.ring_block p r pos⟩,?_,?_⟩
  · cases e : (d.Q S h).decode (ringQuery r) with
    | none => rfl
    | some x =>
      have eq := Physical.ring_inj ((d.Q S h).dec_enc _ _ e)
      subst x
      have yes : Physical.isQuarter r := Physical.q_test _ e
      rcases low with l|l
      · exact ((show (0 : Fin 2) ≠ 1 by decide) (l.symm.trans yes.2.1)).elim
      · exact (l.ne yes.2.2).elim
  · cases e : (d.M h).decode (ringQuery r) with
    | none => rfl
    | some x =>
      have eq := Physical.ring_inj ((d.M h).dec_enc _ _ e)
      subst x
      have test : Physical.kind d.active r = .unary ∨ Physical.kind d.active r = .half :=
        Physical.m_test _ e
      have valid : Physical.valid d.active r :=
        test.elim (fun hu => ((Physical.unary_iff _ _).mp hu).1)
          (fun hh => ((Physical.half_iff _ _).mp hh).1)
      obtain ⟨z,fit,yes⟩ := valid
      have eq : z = p := Physical.position_inj (fit.1.symm.trans pos)
      exact (off (eq ▸ yes)).elim

include a keep hb off in
theorem inactiveVector (record : RecordsLeaf d p) :
    Count.vectorAt p (Count.physicalZeros sk H p) H =
      Count.vectorAt p (ordinaryZeros S h p) h := by
  have z : Count.physicalZeros sk H p = ordinaryZeros S h p := by
    rw [actualZeros a keep hb p,Physical.siteZeros,a.quarter]
    <;> rfl
  have same : Count.LeafStable p (fun r => H (ringQuery r)) (fun r => h (ringQuery r)) :=
    fun r pos low => readRecorded a keep hb r (inRecord off S h r pos low) (record r pos low)
  have tuple : (fun i => H (ringQuery (packets p (ordinaryZeros S h p) i))) =
      (fun i => h (ringQuery (packets p (ordinaryZeros S h p) i))) :=
    funext (inactiveQuarter a keep hb off)
  rw [z,Count.vectorAt,Count.vectorAt,Count.leafLabels same,tuple]

#print axioms inRecord
#print axioms inactiveVector

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
