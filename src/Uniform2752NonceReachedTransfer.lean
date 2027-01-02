import Uniform2752NonceFirstBackground
import Uniform2752NonceObservedOffer
import Uniform2752NonceReachedReplay
import Uniform2752NonceOwnerActive

/-! NonceReachedTransfer2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (threeWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (input result)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs Heap)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (Won)
open _root_.Alias29.U2754.Images
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book


namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l : Receipt}
  {w : Trial Empty} {m : Message} {z : Signature size} {q : TicketRow.Key}
open Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Alias29.U2752.Top.Mem.SignerHeap (topFields inputLeaves)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut Search)

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (request_low)
open Short2755.Primary.RootGame.FitsCert (P)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Reader.PlaceLayers (cls)
open _root_.Alias29.Images.Tree (seed128)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FirstTrial firstHash_off firstHash)

open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Ring)
open Channel Channel.Live
open Count (physicalZeros vectorAt shot_iff)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (HasOffer observedOffer)

theorem firstVector (sk : SecretKey) (m : Message) (h : Hash) (a : BitVec 256) (p : P) :
    vectorAt p (physicalZeros sk (firstHash sk m h a) p) (firstHash sk m h a) =
      vectorAt p (physicalZeros sk h p) h := by
  let g := firstHash sk m h a
  have deep (c : DCell) : g (deepQuery c) = h (deepQuery c) := by
    apply firstHash_off
    apply lowAway
    rw [← encode_eq,deep_low]
    decide
  have labs : U (sampled sk g) g = U (sampled sk h) h := by
    refine (seed_congr _ (sampled sk h) g ?_).trans (labels_eq (sampled sk h) g h ?_)
    · exact fun l _ => deep (seedCell sk l)
    · exact fun l _ _ => deep (l,operands (U (sampled sk h) g) l)
  have zeros : physicalZeros sk g p = physicalZeros sk h p := by
    funext c
    unfold physicalZeros
    rw [labs]
  have rings : (fun r : Ring => g (ringQuery r)) = (fun r : Ring => h (ringQuery r)) := by
    funext r
    apply firstHash_off
    apply lowAway
    simp only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound,ring_low]
    decide
  change vectorAt p (physicalZeros sk g p) g = _
  rw [zeros]
  unfold vectorAt
  rw [rings]
  congr 1
  funext i
  exact congrFun rings _

theorem Reached.activeFirst {u : Paid} {a : BitVec 256} {p : P}
    (reach : s.Reached D w m z) (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (trial : FirstTrial u w.sk m w.h s.pair a p) (eligible : EligiblePaid s.raw s.hash u)
    (obs : s.ActiveObservation u.p (result u .ht0).2.2) : HasOffer u := by
  obtain ⟨b,I,W,e,start,high,ok,seen⟩ := obs
  obtain ⟨_,_,_,_,_,_,_,f,att,_,keep⟩ := reach.fit
  have seen' : ∀ o t i, e.present o t i →
      ExaminedRank (f.menu s.menu s.hash) s.seed s.hash u.p o t i := seen
  have yes := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.activeObserved att keep hb fixed ok True.intro seen'
  obtain ⟨d,t,j,launch,cut⟩ := eligible.1
  refine observedOffer launch cut start high ?_ ?_ yes
  · rw [trial.key,trial.hash]
    exact firstVector _ _ _ _ _
  · intro Q pub
    rw [trial.hash]
    exact (firstHash_off (lowAway Q (byteAway pub.1.2.1))).symm

theorem ReachedObservation.replay (obs : s.ReachedObservation D)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb) :
    s.ReachedReplay D := by
  intro w v m n y z left right l pos
  obtain ⟨r,atR,trace,paid,_⟩ := right.producePaid
  have active := obs v n z right _ rfl r atR (Receipt.callsOf trace) paid (atR.active right)
  have top := left.fit.2.2.2.1
  have hit := ReplayVisits.picks atR
  obtain ⟨u,trial⟩ := ReplayVisits.makeShot top hit m
  obtain ⟨eligible,carry⟩ := left.firstRing right atR hb fixed pack trial
  rw [atR.place.trans trial.place.symm,carry] at active
  have out := left.activeFirst hb fixed trial eligible active
  have won := (ReplayVisits.normalizedShot trial top hit r.x.r).mp ((shot_iff trial.place).mp out)
  exact ReplayVisits.changeInput top hit (ReplayVisits.picks pos) l.x.r won

#print axioms firstVector
#print axioms Reached.activeFirst
#print axioms ReachedObservation.replay
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
