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
include a keep hb in
theorem readExamined (j : Nonces p)
    (visit : d.examined (packets p (ordinaryZeros S h p) j)) :
    H (ringQuery (packets p (ordinaryZeros S h p) j)) =
      h (ringQuery (packets p (ordinaryZeros S h p) j)) := by
  let r := packets p (ordinaryZeros S h p) j
  let Q := d.Q S h
  have yes : Q.isQ r := valid_packet p _ j
  have dec : Q.decode (ringQuery r) = some r := by
    have ex : ∃ v : Ring, Q.isQ v ∧ (ringQuery r).1 = 0 ∧ v.packet = (ringQuery r).2.toNat :=
      ⟨r,yes,rfl,by simp only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound]⟩
    have hit : Q.decode (ringQuery r) = some ex.choose := by rw [QData.decode,dif_pos ex]
    have eq := Physical.ring_inj (Q.dec_enc _ _ hit)
    exact hit.trans (congrArg some eq.symm)
  have ps : Q.Presc r := by
    refine ⟨rfl,rfl,?_⟩
    exact fun _ _ _ => visit
  exact readFamily a keep (ringQuery r) (hb (Bank.included rfl)) 0 r dec ps


def MiddleVisit (d : Menu V) (h : Hash) (r : Ring) : Prop :=
  ((d.M h).kind r = .unary ∨ (d.M h).kind r = .half) ∧ (d.M h).Presc r

include a keep hb in
theorem readMiddle (r : Ring) (visit : MiddleVisit d h r) :
    H (ringQuery r) = h (ringQuery r) := by
  let M := d.M h
  have ex : ∃ v : Ring, (M.kind v = .unary ∨ M.kind v = .half) ∧
      (ringQuery r).1 = 0 ∧ v.packet = (ringQuery r).2.toNat :=
    ⟨r,visit.1,rfl,by simp only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound]⟩
  have hit : M.decode (ringQuery r) = some ex.choose := by rw [MData.decode,dif_pos ex]
  have eq := Physical.ring_inj (M.dec_enc _ _ hit)
  have dec : M.decode (ringQuery r) = some r := hit.trans (congrArg some eq.symm)
  have ps : M.Presc r := visit.2
  have cw : CandWord M h := candWord h _
  have word : M.word r = h (ringQuery r) := by
    rw [MData.word,dif_pos ps]
    exact cw _ _ ps.choose_spec.1 ps.choose_spec.2
  have step : H (ringQuery r) = M.word r :=
    readFamily a keep (ringQuery r) (hb (Bank.included rfl)) 1 r dec ps
  exact step.trans word

#print axioms readExamined
#print axioms readMiddle

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
