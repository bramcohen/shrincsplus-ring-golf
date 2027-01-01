import Uniform2752NonceOneSidedRing
import ReaderPhysicalSuccess2752
import ReaderInstalledFirstPaid2752
import SignLogStartupLeaves2752
import Uniform2752ReaderPhysicalUpper
import SignLogInstalledGridBackground2752

/-! NonceFirstBackground2752. -/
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
open _root_.Alias29.U2752.Signer.Scan.Top.Mem.SignerHeap (topFields inputLeaves)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut Search)

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (request_low)
open Short2755.Primary.RootGame.FitsCert (P)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Reader.PlaceLayers (cls)
open _root_.Alias29.Images.Tree (seed128)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FirstTrial firstHash_off firstHash)

theorem lowAway (t : Query) (h : t.2.toNat % 256 ≠ 3) : unpackWord t.2 0 ≠ 3 := by
  intro eq
  have e := congrArg BitVec.toNat eq
  rw [Physical.word_zero] at e
  change t.2.toNat % 2^64 = 3 at e
  apply h
  rw [← Nat.mod_mod_of_dvd t.2.toNat (by norm_num : 256 ∣ 2^64),e] <;> rfl

theorem byteAway {w : ℕ} (h : w % 256 = 4 ∨ w % 256 = 0) : w % 256 ≠ 3 := by
  rcases h with e | e <;> rw [e] <;> decide

theorem chainAway {q : Query} {k : ℕ} (ck : cls q = some k) : unpackWord q.2 0 ≠ 3 := by
  have kind : Physical.chainKind (classifyQuery q) := by
    unfold cls at ck
    cases e : classifyQuery q <;> rw [e] at ck <;> first | trivial | contradiction
  have tag := (Physical.class_cell (q := q) (.inl kind)).2
  exact lowAway q (byteAway (Or.elim tag (fun l => .inr l.1) (fun r => .inl r.1)))

variable {u : Paid} {y : Signature size}

theorem Reached.firstBackground (reach : s.Reached D w m y)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    {a : BitVec 256} {p : P} (first : FirstTrial u w.sk m w.h s.pair a p) :
    RingBackground s.raw s.hash u := by
  unfold RingBackground
  rw [first.key,first.hash]
  obtain ⟨_,_,coeff,_,_,_,_,_,attach,_,keep⟩ := reach.fit
  have off (t : Query) (ht : t.2.toNat % 256 ≠ 3) :
      firstHash w.sk m w.h a t = w.h t := firstHash_off (lowAway t ht)
  refine ⟨?_,?_,?_,?_⟩
  · refine Eq.trans ?_ (TopReplay.trueLeaf attach keep hb coeff pack)
    exact LostBound.eval_eq_of_qall SignerLog.Scan.TargetStages.common _
      (SignerLog.Scan.TargetStages.qall_leaves_common w.sk) (fun _ ok => firstHash_off ok.1)
  · intro b
    exact (off (request (seed128 w.sk) b) (by rw [request_low]; decide)).trans (coeff b)
  · intro t mem k ck
    exact (firstHash_off (chainAway ck)).trans (TopReplay.scheduled attach keep hb pack t mem k ck)
  · intro t dir
    exact (off t (byteAway dir.2.1)).trans (DirectGate.read attach keep hb fixed dir)

theorem Reached.firstRing {v : Trial Empty} {n : Message}
    (reach : s.Reached D w m y) (right : s.Reached D v n z)
    (pos : l.At s v n (issuedKey v n z) z)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (first : FirstTrial u w.sk m w.h s.pair l.x.a (v.place n z)) :
    EligiblePaid s.raw s.hash u ∧ (result l.x .ht0).2.2 = (result u .ht0).2.2 :=
  (pos.eligiblePaid right hb fixed pack).acrossBank (pos.place.trans first.place.symm)
    (reach.firstBackground hb fixed pack first) first.bank

#print axioms lowAway
#print axioms byteAway
#print axioms chainAway
#print axioms Reached.firstBackground
#print axioms Reached.firstRing
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
