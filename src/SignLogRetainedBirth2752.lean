import SignLogRetainedLast2752
import SignLogLinkedRows2752
import HT3MatchedFields2752
import OwnerMatched2752

/-! See SignLogRetainedBirth2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Verifier.PathBudget (width start repeats handoff leafIndex treeKind shallow)
open Verifier.Reference.Selected (Rows Table rowPair payloadAt Columns tipPacket Edges Joined)
open Keygen.RootPackets (Pair)
open Attached.Route.HeadTrail (targetState labels)
open Uniform2752.CountScreen hiding row
open Stores.UpperOffer (Tree)
open Stores.UpperOffer.Callback (Completed Back)
variable {r : Retained x d w z s i}
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.U2752.HT3.Matched (Record)
variable {h : Hash} {H T : Word} {p : Pair} {X : BitVec 128} {v : BitVec 256} {M : ℕ}

def mergeWords (H T : Word) (p : Pair) : ℕ → Word
  | 0 => H
  | 1 => T
  | 2 => p.1.extractLsb' 0 64
  | 3 => p.1.extractLsb' 64 64
  | 4 => p.2.extractLsb' 0 64
  | 5 => p.2.extractLsb' 64 64
  | _ => 0

def PairWriteAt (h : Hash) (H T : Word) (p : Pair) (X : BitVec 128) : Prop :=
  ∃ s t : MachineState, ∃ M : ℕ,
    TopHash.header s = H ∧ s.getMem 0x2008 = T ∧ callbackPair s = p ∧
    Record s t (h (OwnerMatched.request s)) M ∧ X = packCell t (TopHash.slot s)

theorem mergeRequest (s : MachineState) :
    OwnerMatched.request s =
      TopHash.packet (mergeWords (TopHash.header s) (s.getMem 0x2008) (callbackPair s)) := by
  apply congrArg (mkQuery 1 le_rfl)
  funext j
  match j with
  | 0 | 1 => rfl
  | 2 | 3 | 4 | 5 =>
    simp (disch := decide) [TopHash.pairWords,mergeWords,callbackPair,
      BitVec.extractLsb'_append_eq_of_add_le,BitVec.extractLsb'_append_eq_of_le]
  | _+6 => rfl

theorem recordParent (wr : Record s t v M) :
    packCell t (TopHash.slot s) = PathMerge.parent v := by
  rw [packCell,wr.hi,wr.lo,TopHash.high,BitVec.or_comm]
  rfl

theorem pairParent (wr : PairWriteAt h H T p X) :
    X = PathMerge.parent (h (TopHash.packet (mergeWords H T p))) := by
  obtain ⟨s,t,m,rfl,rfl,rfl,entry,copy⟩ := wr
  rw [copy,recordParent entry,mergeRequest]

def mergeHeader (k l idx level : ℕ) : Word :=
  BitVec.ofNat 64 (BitVec.ofNat 40 (k % 16 * 2^8 + l % 16 * 2^12 +
    idx % 4096 * 2^16 + level % 32 * 2^28)).toNat

theorem mergeCircuit (k l tree idx level : ℕ) (p : Pair) :
    TopHash.packet (mergeWords (mergeHeader k l idx level) (BitVec.ofNat 64 tree) p) =
    (PathMerge.circuit k l tree idx level 0 (p.1.setWidth 129) (p.2.setWidth 129)).query := by
  have high (x : BitVec 128) : PathMerge.high (x.setWidth 129) = 0 := by
    rw [PathMerge.high,BitVec.getLsbD_setWidth,BitVec.getLsbD_of_ge x 128 (by decide)]
    rfl
  apply congrArg (mkQuery 1 le_rfl)
  funext j
  match j with
  | 0 => simp [PathMerge.Pair.words,PathMerge.circuit,mergeWords,mergeHeader,high]
  | 1 => rfl
  | 2 | 3 | 4 | 5 =>
    simp (disch := decide) [PathMerge.Pair.words,PathMerge.circuit,mergeWords,
      BitVec.extractLsb'_setWidth_of_le]
  | _+6 => rfl

def foldHeader (kind dir height : Word) := (kind ||| ((dir >>> 1) <<< 16)) ||| (height <<< 28)

theorem mergeFold (kind tree dir height : Word) (p : Pair) :
    TopHash.packet (mergeWords (foldHeader kind dir height) tree p) =
      mkQuery 1 le_rfl (Verifier.PathFold.words kind tree dir height p) := by
  apply congrArg (mkQuery 1 le_rfl)
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl

theorem rowFit {A B : Table} (rows : Rows x.h r.a r.wire A B) :
    Verifier.RootWords.Fits (rowPair r.a A B 0).1 ∧
    Verifier.RootWords.Fits (rowPair r.a A B 0).2 := by
  rw [← rows.labels]
  exact Verifier.RootWords.labels_fit _ _ _

#print axioms mergeWords
#print axioms PairWriteAt
#print axioms mergeHeader
#print axioms foldHeader

#print axioms mergeRequest
#print axioms recordParent
#print axioms pairParent
#print axioms mergeCircuit
#print axioms mergeFold
#print axioms rowFit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
