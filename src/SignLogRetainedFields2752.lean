import SignLogRetainedCarry2752
import SignWinningMarks

/-! See SignLogRetainedCarry2752.md. -/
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
open Attached (Layer lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber stepDirection walkHeader maxDepth_eq)
variable {before out : MachineState} {l : Layer} {m : ℕ}
open LowerLeaf (chains rounds)
open Verifier.Reference.Selected (PlainRun Filled)
variable {ys : PairWrite.Ends} {j k : ℕ} {Y : Fin 4 → PairWrite.Ends}
open Attached.Route.HeadTrail (fieldOf)

def Retained.fieldAt (r : Retained x d w z s i) (n : ℕ) :=
  OwnerFinish.input x.rowIndex (observed (profileIndex r.a) x.rowIndex s) s (x.h (query s)) n

theorem Retained.markField (r : Retained x d w z s i) (j : Fin 131) :
    (r.wire.marks j).val = r.fieldAt (2+j.val) := rfl

theorem KeptHead.revealedField (head : KeptHead r) (l : Layer) (hj : j < Attached.count l) :
    r.fieldAt (fieldOf l + j) =
      (OwnerCodec.bytes (Attached.markValue l (r.callback l) j)).toNat := by
  have range : 69 ≤ fieldOf l+j ∧ fieldOf l+j < 134 := by
    cases l <;> simp only [fieldOf,Attached.count] at hj ⊢ <;> omega
  unfold Retained.fieldAt OwnerFinish.input OwnerFinish.expected OwnerCodec.replacement
  rw [dif_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),Option.getD_none,head.fixedMark l j hj] <;> rfl

theorem Retained.winningField (r : Retained x d w z s i) (j : Fin 21) :
    r.fieldAt (48+j.val) =
      (OwnerCodec.bytes (Reveal.lowerValue s (LowerLeaf.markAddr .ht0
        (LowerLeaf.slot .ht0 j.val (53 - Stores.OwnerOffer.Callback.decoded (x.h (query s)) j))))).toNat := by
  unfold Retained.fieldAt
  rw [OwnerFinish.input_winning] <;> rfl

def readField (r : Retained x d w z s i) (l : Layer) (j : ℕ) :=
  r.fieldAt (Verifier.Plain.first (wireIndex l) + j)

theorem KeptHead.readOne (head : KeptHead r) (hj : j < 22) :
    readField r .ht1 j = (OwnerCodec.bytes (Reveal.lowerValue (r.revealAt .ht1)
      (Reveal.Lower.source .one (r.revealAt .ht1) j))).toNat :=
  head.revealedField .ht0 hj

theorem KeptHead.readTwo (head : KeptHead r) (hj : j < 21) :
    readField r .ht2 j = (OwnerCodec.bytes (Reveal.lowerValue (r.revealAt .ht2)
      (Reveal.Lower.source .two (r.revealAt .ht2) j))).toNat :=
  head.revealedField .ht1 hj

#print axioms Retained.fieldAt
#print axioms readField

#print axioms Retained.markField
#print axioms KeptHead.revealedField
#print axioms Retained.winningField
#print axioms KeptHead.readOne
#print axioms KeptHead.readTwo
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
