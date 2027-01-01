import SignLogRetainedBuffer2752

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
open LowerLeaf (chains rounds)
open Verifier.Reference.Selected (PlainRun Filled)
variable {ys : PairWrite.Ends} {j k : ℕ} {Y : Fin 4 → PairWrite.Ends}

theorem KeptHead.plainRuns (head : KeptHead r) (low : r.lowerTables Y)
    (hj : j < (layer (wireIndex l).val).plain) (hk : k ≤ rounds l) :
    ∃ X, MarkRead l (r.callback l) (LowerLeaf.slot l j k) X ∧
      PlainRun x.h (r.addressAt l j) k (rounds l-k) X (Y (wireIndex l) j) := by
  rw [lowerPlain] at hj
  have hd : j < chains l := by unfold chains; omega
  obtain ⟨st,calls,build,buf,_,sel⟩ := head.bufferAt l
  obtain ⟨hf,small⟩ := selectedBound x.p l
  rw [head.addressAt l j]
  let q := plainAddr l ((r.lowerStart l).getReg .x11) (Attached.Route.row x.p l) j
  have runs := build.marks hf sel (low l) hd (plainLaw x.h q hj)
    (fun _ _ leaf col idx _ pack => plainReady pack hd small leaf col idx)
  obtain ⟨X,cell,step⟩ := runs.move hd buf k hk
  exact ⟨X,cell,step.plain⟩

theorem KeptHead.foldRuns (head : KeptHead r) (low : r.lowerTables Y)
    (c : Fin 9) (hk : k ≤ rounds l) :
    ∃ X, MarkRead l (r.callback l) (LowerLeaf.slot l (Verifier.Absorb.index (wireIndex l) c.val) k) X ∧
      Filled x.h (wireIndex l) c (Y (wireIndex l))
        (foldAddr (r.addressAt l (Verifier.Absorb.index (wireIndex l) c.val))) k
        (rounds l-k) X (Y (wireIndex l) (Verifier.Absorb.index (wireIndex l) c.val)) := by
  let j := Verifier.Absorb.index (wireIndex l) c.val
  have pos : j = LowerLeaf.plain l + c.val := by
    unfold j Verifier.Absorb.index
    rw [lowerPlain]
  have hd : j < chains l := by unfold chains; omega
  obtain ⟨st,calls,build,buf,_,sel⟩ := head.bufferAt l
  obtain ⟨hf,small⟩ := selectedBound x.p l
  rw [head.addressAt l]
  let q := plainAddr l ((r.lowerStart l).getReg .x11) (Attached.Route.row x.p l) j
  have runs := build.marks hf sel (low l) hd (foldLaw x.h q (Y (wireIndex l)) pos)
    (fun _ _ leaf col idx prev pack => foldReady pack hd small leaf col idx prev)
  obtain ⟨X,cell,step⟩ := runs.move hd buf k hk
  exact ⟨X,cell,step.filled (by omega)⟩

#print axioms KeptHead.plainRuns
#print axioms KeptHead.foldRuns
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
