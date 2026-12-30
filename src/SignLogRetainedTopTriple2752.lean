import SignLogRetainedTopAnswer2752

/-! See SignLogRetainedTopTip2752.md and SignLogRetainedLeafWord2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (profile topCount)
open Uniform2752.Digest (Place layout)
open Verifier.Descriptors (profileIndex)
open Verifier.Reference.Selected (leafWord)
open Verifier.PathBudget (width start repeats leafIndex treeKind shallow cutoff)
open SignerLog.HT3Walk (WalkCopy savedValue savedHeader savedTag)
open SignerLog.HT3Clear (TopStart)
variable {x : Paid} {d w z s i a t : MachineState} {r : Retained x d w z s i}
  {p : Place} {K : Fin 4} {m j : Nat}

open Alias29.U2752.LogHeap.Logical.Traverse (stepDirection)
open Alias29.U2752.LogCap.BootProof (FirstSeek)
open Attached.Route.HeadTrail (labels)

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.HT3Walk (SlotEq StaticCopy frame TopOrigin savedTipValue)
open Signer.SaveTop (source)
open Verifier.Reference.Selected (tipPacket)
open Verifier.Leaf (Packet)
open Attached.Route.HeadTrail (nonces)
variable {f k : Nat} {q : Word} {v u : MachineState} {P : Packet}

def TopTriple (a : MachineState) (f : Nat) (P : Packet) : Prop :=
  topPart a f 0 = P.x.extractLsb' 0 64 ∧
  topPart a f 1 = P.x.extractLsb' 64 64 ∧
  topPart a f 2 = HT3.word (PairWrite.high P.x) ∧
  topPart a f 3 = P.y.extractLsb' 0 64 ∧
  topPart a f 4 = P.y.extractLsb' 64 64 ∧
  topPart a f 5 = HT3.word (PairWrite.high P.y) ∧
  topPart a f 6 = P.z.extractLsb' 0 64 ∧
  topPart a f 7 = P.z.extractLsb' 64 64 ∧
  topPart a f 8 = HT3.word (PairWrite.high P.z)

theorem TopTriple.header (tr : TopTriple a f P) (layer : P.layer = 3)
    (leaf : P.leaf = f) (bound : f < 412) :
    topWords a f (HT3.word P.nonce.val) 0 = P.input 0 := by
  obtain ⟨_,_,x,_,_,y,_,_,z⟩ := tr
  have eq := retainedLeafWord P (by rw [leaf]; exact Nat.lt_trans bound (by decide))
  rw [show P.layer.val = 3 by rw [layer]; rfl,leaf] at eq
  rw [topWords,topBase,x,y,z]
  exact eq

theorem TopTriple.words (tr : TopTriple a f P) (layer : P.layer = 3)
    (leaf : P.leaf = f) (bound : f < 412) (tree : P.tree = 0) :
    topWords a f (HT3.word P.nonce.val) = P.input := by
  have hd := tr.header layer leaf bound
  obtain ⟨x,y,_,u,v,_,b,c,_⟩ := tr
  funext n
  match n with
  | 0 => exact hd
  | 1 =>
    change (0 : Word) = BitVec.ofNat 64 P.tree.toNat
    rw [BitVec.ofNat_toNat,tree]
  | 2 => exact x
  | 3 => exact y
  | 4 => exact u
  | 5 => exact v
  | 6 => exact b
  | 7 => exact c
  | n+8 =>
    change (0 : Word) = Alias29.Images.FieldTree.nodesPayloadWord P.nodes (n+8-2)
    unfold Alias29.Images.FieldTree.nodesPayloadWord
    rw [List.getElem?_eq_none (by change 3 ≤ (n+8-2)/2; omega)]
    rfl

#print axioms TopTriple.header
#print axioms TopTriple.words
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
