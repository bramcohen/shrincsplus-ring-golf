import SignLogRetainedSaved2752

/-! See SignLogRetainedBuffer2752.md. -/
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
open LowerLeaf (chains rounds chosen)
open Verifier.Reference.Selected (PlainRun Filled)
variable {ys : PairWrite.Ends} {j k : ℕ} {Y : Fin 4 → PairWrite.Ends}

def Retained.callback (r : Retained x d w z s i) (l : Layer) := r.pr.first (lower l)

theorem KeptHead.stageAt (head : KeptHead r) (l : Layer) :
    StageReturn x d l (r.lowerStart l) (r.callback l) := by
  cases l with
  | ht0 => exact head.stages.zero
  | ht1 => exact head.stages.one
  | ht2 => exact head.stages.two

theorem KeptHead.bufferAt (head : KeptHead r) (l : Layer) :
    ∃ st calls, Builder x.h l (r.lowerStart l) st calls ∧
      LowerLeaf.All.Buffer l st (r.callback l) ∧
      (r.lowerStart l).getReg .x11 = Verifier.DrawEntry.tree r.a (wireIndex l) ∧
      ((r.lowerStart l).getMem (chosen l)).toNat = Attached.Route.row x.p l := by
  have stage := head.stageAt l
  obtain ⟨I,G,st,calls,build,shared,buf,tree,_⟩ := stage.archive
  refine ⟨st,calls,build,buf l,build.tree.symm.trans (shared.1.trans
    (BitVec.eq_of_toNat_eq (tree.trans (stage.treeNumberEq r).symm))),?_⟩
  rw [show chosen l = Lower.rowSlot (lower l) by cases l <;> rfl,
    stage.req.toSaved.row_index,HT3.word,BitVec.toNat_ofNat]
  have bound := Attached.Route.row_bound x.p l
  have lim : Lower.limit (lower l) ≤ 992 := by cases l <;> decide
  exact Nat.mod_eq_of_lt (by omega)

theorem selectedBound (p : Place) (l : Layer) :
    Attached.Route.row p l < LowerLeaf.count l ∧ Attached.Route.row p l < 4096 := by
  have bound := Attached.Route.row_bound p l
  have lim : Lower.limit (lower l) ≤ 992 := by cases l <;> decide
  rw [show LowerLeaf.count l = Lower.limit (lower l) by cases l <;> rfl]
  exact ⟨bound,by omega⟩

def Retained.addressAt (r : Retained x d w z s i) (l : Layer) (j : ℕ) : ChainDigit.Address :=
  ⟨(wireIndex l).val,(Verifier.DrawEntry.tree r.a (wireIndex l)).toNat,
    Verifier.DrawEntry.leaf r.a (wireIndex l),j⟩

theorem KeptHead.addressAt (head : KeptHead r) (l : Layer) (j : ℕ) :
    r.addressAt l j = plainAddr l ((r.lowerStart l).getReg .x11) (Attached.Route.row x.p l) j := by
  obtain ⟨_,_,_,_,tree,_⟩ := head.bufferAt l
  rw [Retained.addressAt,plainAddr,r.leafAt l,tree]
  cases l <;> rfl

#print axioms Retained.callback
#print axioms Retained.addressAt

#print axioms KeptHead.stageAt
#print axioms KeptHead.bufferAt
#print axioms selectedBound
#print axioms KeptHead.addressAt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
