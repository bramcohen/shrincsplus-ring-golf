import SignLogA5Slots2752
import LeafRetainedReveal
import SignLogIndexedBootPaths2752
import SignLogIndexedReports2752
import SignLogIndexedLaunch2752
import SignLogRingPaidSearch2752
import SignHeadEarlier
import SignHeadTopInputs

/-! Handed lower calls on the same paid selection. See SignLogA5Tagged2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.U2752.Signer.Scan
open Attached (Layer lower markValue revealSteps advanceCost)
open Attached.Route (Request Following Handed HeadTrail row HeadFrame)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752
open Uniform2752.Asked (calls)
open Issue (Prefix TracePrefix Endpoint Ready treeRun ownerStop haltRun)
open Alias29.Contest.SaltWire (Salt)
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.LogCap (HasCounts)
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

structure Paid where
  sk : SecretKey
  m : Message
  h : Hash
  roots : Node × Node
  tree : MachineState
  fs : Uniform2752.Loop.History Place
  i : ℕ
  j : ℕ
  old : MachineState
  t : MachineState
  p : Place
  top : evalWithAnswerFn h (root scanFull sk) = some roots
  returned : LogCap.BootProof.Returned sk m h roots tree
  front : OwnerStartup sk m h
  started : Started sk m h (evalWithAnswerFn h (startup sk m))
  scan : LogCap.ScanAt (LogCap.tailEntry sk m) tree h
    (Signer.TopTokens.mark roots) fs i j old
  selected : Uniform2752.GiveUp.Phys.selectPhys (Signer.TopTokens.mark roots)
    fs (LogCap.answer (LogCap.tailEntry sk m) h i) = some p
  paying : Paying old t i (LogCap.answer (LogCap.tailEntry sk m) h i) p

def Paid.entry (x : Paid) := LogCap.tailEntry x.sk x.m
def Paid.v (x : Paid) := evalWithAnswerFn x.h (startup x.sk x.m)
def Paid.a (x : Paid) := LogCap.answer x.entry x.h x.i
def Paid.r (x : Paid) := LogCap.saltAt x.entry x.h x.i
def Paid.n (x : Paid) := 2^25 - (x.i+1)
def Paid.k (x : Paid) := 26 - (x.j+1)

def TopBank (s : MachineState) : Prop :=
  ∀ k, k < 389340 → (OwnerCodec.bytes (Alias29.U2752.Retained.read s k)).toNat < 2^121 * 131

theorem TopBank.move {s t : MachineState} (b : TopBank s) (kept : Alias29.U2752.Retained.Kept s t) : TopBank t := by
  intro k hk
  rw [kept k hk]
  exact b k hk

def FlatBank (base rows width : ℕ) (s : MachineState) : Prop :=
  ∀ i, i < rows → ∀ j, j < width →
    (OwnerCodec.bytes (Reveal.lowerValue s (Reveal.atN (base + 24*(width*i+j))))).toNat <
      2^121 * 131

def nextBank : Layer → MachineState → Prop
  | .ht2 => FlatBank 0x820000 21 54
  | .ht1 => FlatBank 0x810000 22 43
  | .ht0 => FlatBank 0x800000 21 54

def currentBank : Layer → MachineState → Prop
  | .ht2 => TopBank
  | .ht1 => nextBank .ht2
  | .ht0 => nextBank .ht1

structure Launch (x : Paid) (d w : MachineState) : Prop where
  siblings : PathWire.TopSiblings x.p d
  bank : TopBank w
  decode : Steps image x.t 310 424 d
  hit : AttachedEntry x.entry x.h x.old d x.n x.k x.a x.p
  table : PathData.Table d
  top : HT3.Output x.p.2.2.2.val d w
  frame : HT3.PathFrame d w
  request : Request retryExtra x.old d x.p x.n x.k .ht2 w
  counts : HasCounts w
  pads : PathWire.ZeroPads x.old
  blank : HeadTrail.Blank d
  other : HeadTrail.other x.p d < 2^62 * 190214365
  nonce : (HT3.nonceValue d x.p.2.2.2.val).toNat < Wire.leafNonceR 3
  label : HT3.label d x.p.2.2.2.val < 131 * 2^120

def wireIndex : Layer → Fin 4
  | .ht2 => 2
  | .ht1 => 1
  | .ht0 => 0

def sourceBounds (p : Place) (l : Layer) (s : MachineState)
    (pairs : Lower.Pairs) : Prop :=
  (Lower.nonce s (Lower.chosen (lower l) (row p l) 0 pairs)).toNat <
    Wire.leafNonceR (wireIndex l) ∧
  Lower.label (lower l) (row p l) pairs s <
    131 * 2^HeadTrail.width (wireIndex l) ∧
  ∀ j, j < Attached.count l →
    (OwnerCodec.bytes (markValue l s j)).toNat < 2^121 * 131

def handedStep (x : Paid) (d : MachineState) (l : Layer)
    (s : MachineState) (y : ℕ) (u z : MachineState) : Prop :=
  readTarget u = y ∧ HasCounts u ∧
  Prefix image x.h (PathWindow.nextStop l) u z
    (revealSteps l + advanceCost l) ∧
  LowerFrame u z ∧ Following retryExtra x.old d x.p x.n x.k l z ∧
  readTarget z = y ∧ HasCounts z ∧
  ∃ stage : PathWire.Stage x.p (lower l) s z,
    stage.last = u ∧ Handed l stage ∧
    sourceBounds x.p l stage.first stage.pairs ∧
    PathWire.LowerSiblings x.p (lower l) stage.pairs stage.first ∧ TopBank z ∧ nextBank l z

def priorTo (x : Paid) (d w : MachineState) : Layer → MachineState → Prop
  | .ht2, s => s = w
  | .ht1, s => ∃ y u, handedStep x d .ht2 w y u s
  | .ht0, s => ∃ y u z y' u',
      handedStep x d .ht2 w y u z ∧ handedStep x d .ht1 z y' u' s

def nextReady (x : Paid) (d w : MachineState) (l : Layer) : Ready :=
  fun y u => ∃ s z, priorTo x d w l s ∧ handedStep x d l s y u z

def incoming (x : Paid) (d w : MachineState) : Layer → Ready
  | .ht2 => fun y u => y = 0 ∧ u = w
  | .ht1 => nextReady x d w .ht2
  | .ht0 => nextReady x d w .ht1

def baseAt (p : Place) : Layer → Place
  | .ht2 => (0,0,0,p.2.2.2)
  | .ht1 => (0,0,p.2.2)
  | .ht0 => (0,p.2)

def chosenAt (p : Place) : Layer → Place
  | .ht2 => (0,0,p.2.2)
  | .ht1 => (0,p.2)
  | .ht0 => p

def allowance : Layer → ℕ
  | .ht2 => 721000000
  | .ht1 => 698000567
  | .ht0 => 674000346

theorem history :
  ∀ (x : Paid) (d w : MachineState), Launch x d w →
    ∀ y u, nextReady x d w .ht0 y u →
    ∃ z, Prefix image x.h ownerStop u z
        (revealSteps .ht0 + advanceCost .ht0) ∧
      LowerFrame u z ∧ Attached.Route.Ring retryExtra x.old d x.p x.n x.k z ∧
      readTarget z = y ∧ HasCounts z ∧ TopBank z ∧ nextBank .ht0 z ∧
      PathWire.Stored (PathWire.profile x.p) z ∧
      ∃ pr : PathWire.Prior x.p d z,
        pr.call2 = w ∧ pr.ring = z ∧ HeadTrail pr ∧ HeadTrail.Inputs pr ∧
        ∀ l, ∀ j, j < Attached.count l →
          (OwnerCodec.bytes (markValue l (pr.first (lower l)) j)).toNat <
            2^121 * 131 := by
  intro x d w launch y u ready
  obtain ⟨s0,z,prev,finalStep⟩ := ready
  obtain ⟨y2,u2,s1,y1,u1,two,one⟩ := prev
  obtain ⟨_,_,_,_,_,_,_,a2,_,h2,b2,slots2,_,_⟩ := two
  obtain ⟨_,_,_,_,_,_,_,a1,_,h1,b1,slots1,_,_⟩ := one
  obtain ⟨_,_,pre,fr,ring,target,tab,a0,_,h0,b0,slots0,top,bank⟩ := finalStep
  let pr : PathWire.Prior x.p d z :=
    ⟨w,s1,s0,z,launch.table,launch.top,launch.frame,a2,a1,a0,fun _ _ _ => rfl⟩
  have initial := PathWire.topPrefix launch.table launch.top launch.siblings
  have saved := a0.store (a1.store (a2.store initial slots2) slots1) slots0
  refine ⟨z,pre,fr,ring,target,tab,top,bank,saved,pr,rfl,rfl,⟨h2,h1,h0,fun _ _ => rfl⟩,?_,?_⟩
  · refine ⟨launch.blank,launch.other,?_,?_⟩
    · apply HeadTrail.four
      · exact b0.1
      · exact b1.1
      · exact b2.1
      · exact launch.nonce
    · apply HeadTrail.four
      · exact b0.2.1
      · exact b1.2.1
      · exact b2.2.1
      · exact launch.label
  · intro l
    cases l with
    | ht2 => exact b2.2.2
    | ht1 => exact b1.2.2
    | ht0 => exact b0.2.2

#print axioms TopBank.move
#print axioms history
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
