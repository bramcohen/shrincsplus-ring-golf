import SignLogRetainedChain2752

/-! See SignLogRetainedPlain2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open LowerLeaf (chains rounds slot markAddr slot_lt mark_nat buf_range earlierMark
  AtMark Turn ViaMarks Body Chain Via SmallAcc)
open LeafMark (live endpointAddr)
open PairWrite (Node Ends)
variable {l : Layer} {d k j n : ℕ} {s t u v : MachineState} {h : Hash}
  {F : ℕ → Node → Node} {P : MachineState → Prop} {X Z : Node}
open LowerLeaf (PacketExit Fed pads turn_spec)
open Verifier.Reference.Selected (PlainRun Filled)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.U2752.Signer.Scan
variable {tree : Word} {f : ℕ} {q : ChainDigit.Address}

def plainAddr (l : Layer) (tree : Word) (f d : ℕ) : ChainDigit.Address :=
  ⟨LowerLeaf.layer l,tree.toNat,f,d⟩

structure PlainAt (q : ChainDigit.Address) (s : MachineState) : Prop where
  hdr : s.getReg .x30 = HT3.word q.low
  idx : s.getMem 0x2008 = HT3.word q.tree
  zero : ∀ p ∈ pads, s.getMem p = 0

theorem lowField (l : Layer) (tree : Word) (hd : d < chains l) (hf : f < 4096)
    (leaf : s.getReg .x4 = HT3.word f) (col : s.getReg .x9 = HT3.word d) :
    LowerLeaf.word l s = HT3.word (plainAddr l tree f d).low := by
  have ll : LowerLeaf.layer l < 16 := by cases l <;> decide
  have dd := hd.trans_le (LowerLeaf.max_chains l)
  rw [LowerLeaf.word,leaf,col,BitVec.or_comm (HT3.word f <<< (16:ℕ))]
  change (HT3.word (4096 * LowerLeaf.layer l) ||| (HT3.word f <<< (16:ℕ))) |||
    (HT3.word d <<< (28:ℕ)) = _
  rw [insertField (4096 * LowerLeaf.layer l) f 16 (by omega) (by omega),
    insertField (4096 * LowerLeaf.layer l + f * 2^16) d 28 (by omega) (by omega)]
  simp only [plainAddr,ChainDigit.Address.low]
  rw [Nat.mod_eq_of_lt ll,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt (show d < 32 by omega),
    Nat.mul_comm 4096]
  rfl

theorem plainReady (a : PacketExit l s t) (hd : d < chains l) (hf : f < 4096)
    (leaf : s.getReg .x4 = HT3.word f) (col : s.getReg .x9 = HT3.word d)
    (idx : s.getMem 0x2008 = tree) : PlainAt (plainAddr l tree f d) t := by
  refine ⟨a.hdr.trans (lowField l tree hd hf leaf col),?_,a.pad⟩
  rw [a.frame _ (by decide),idx]
  change tree = BitVec.ofNat 64 tree.toNat
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem roundBound (hk : k < rounds l) : k < 128 :=
  hk.trans_le (by cases l <;> decide)

theorem liveHeader (q : ChainDigit.Address) (mask : Word) (hk : k < 128) :
    (mask <<< (40:ℕ)) ||| (HT3.word k <<< (33:ℕ)) ||| HT3.word q.low =
    q.header k ||| (mask <<< (40:ℕ)) := by
  rw [BitVec.or_comm,BitVec.or_comm (mask <<< (40:ℕ)),← BitVec.or_assoc]
  exact congrArg (fun v => v ||| (mask <<< (40:ℕ)))
    (insertField q.low k 33 (by unfold ChainDigit.Address.low; omega)
      (by unfold ChainDigit.Address.low; omega))

#print axioms plainAddr
#print axioms PlainAt

#print axioms lowField
#print axioms plainReady
#print axioms roundBound
#print axioms liveHeader
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
