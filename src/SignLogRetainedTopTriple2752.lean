import SignLogRetainedTopOpening2752

noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false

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

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem TopRun.tipValue (run : TopRun x d a t) (bound : f < 412) :
    savedValue d (HT3.leaf f) =
      PathMerge.parent (x.h (TopHash.packet (topWords a f (HT3.nonceValue d f)))) := by
  obtain ⟨lo,hi⟩ := HT3.leaf_bounds bound
  rw [savedValue,savedCell run.walk.saved _ (by omega) hi]
  have nonce := run.nonceWord bound
  cases run.walk.origin run.first.loaded (by omega) hi with
  | initial row slot eq =>
    have zero : f = 0 := by unfold HT3.leaf at row; split at row <;> omega
    rw [nonce,eq.links,eq.packed,slot,zero]
    change packCell a 0x4bbb50 = PathMerge.parent
      (x.h (TopHash.packet (topWords a 0 ((extractWord32 (a.getMem 0x4bbb60) 0).zeroExtend 64))))
    rw [run.first.loaded.nonce]
    exact run.opening
  | @tip v u m tip copy ptrV slot fit md wr eq =>
    have fields := copy.requestFields run.first.loaded (by omega : 1 ≤ HT3.leaf f) hi
    have base := fields.headerAt ptrV
    have triple := fields.pointer ptrV tip
    obtain ⟨idx,hdr⟩ := topTipLayout ⟨f,bound⟩
    change Alias29.U2752.HT3.Frames.leafNo (HT3.leaf f) = f at idx
    change savedHeader (HT3.leaf f) = topBase f at hdr
    rw [idx] at triple
    have key : HT3.nonceValue d f = ((TopHash.nonce v).truncate 32).zeroExtend 64 := by
      obtain ⟨p,_,pos,entry⟩ := wr
      rw [nonce,eq.links,← slot,← pos,entry.left]
    rw [← slot] at eq ⊢
    have words := topTripleWords copy run.boot bound (base.trans hdr) triple key
    rw [← words]
    exact (savedTipValue wr eq).1
  | pair inner => omega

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
  have high (v : PairWrite.Node) : PairWrite.high v < 2 := by unfold PairWrite.high; split <;> decide
  have a1 := high P.x
  have a2 := high P.y
  have a3 := high P.z
  have n := P.nonce_lt
  rw [topWords,topBase,x,y,z,P.input_head,P.mask_eq,
    Verifier.Leaf.Packet.head,Nat.mod_eq_of_lt (show P.leaf < 4096 by omega),leaf,show P.layer.val = 3 by rw [layer]; rfl]
  change (((HT3.word _ ||| (HT3.word P.nonce.val <<< (33:ℕ))) |||
    (HT3.word (PairWrite.high P.x) <<< (40:ℕ))) |||
    (HT3.word (PairWrite.high P.y) <<< (41:ℕ))) |||
    (HT3.word (PairWrite.high P.z) <<< (42:ℕ)) = HT3.word _
  let b := 256 + 3 * 2^12 + f * 2^16
  let u := b + P.nonce.val * 2^33
  let v := u + PairWrite.high P.x * 2^40
  let w := v + PairWrite.high P.y * 2^41
  have hb : b < 2^33 := by unfold b; omega
  have hu : u < 2^40 := by unfold u; omega
  have hv : v < 2^41 := by unfold v; omega
  have hw : w < 2^42 := by unfold w; omega
  rw [insertField b P.nonce.val 33 hb (by unfold u at hu; omega),
    insertField u (PairWrite.high P.x) 40 hu (by unfold v at hv; omega),
    insertField v (PairWrite.high P.y) 41 hv (by unfold w at hw; omega),
    insertField w (PairWrite.high P.z) 42 hw (by omega)]
  apply congrArg HT3.word
  unfold w v u b
  change _ = 256 + 3 * 2^12 + f * 2^16 + P.nonce.val * 2^33 + _
  omega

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

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
