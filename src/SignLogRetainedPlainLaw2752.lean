import SignLogRetainedPlain2752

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

def plainStep (h : Hash) (q : ChainDigit.Address) (k : ℕ) (X : Node) :=
  ChainDigit.advance (h (q.query k X))

theorem PlainAt.query (p : PlainAt q s) (hd : d < LowerLeaf.plain l)
    (e : AtMark l s 0 d k) (hk : k < rounds l) (a : live s X)
    (fed : Fed l d k s t) : mkQuery 1 le_rfl (LeafMark.packet t) = q.query k X := by
  obtain ⟨hi,zero⟩ := fed.plainCase hd
  obtain ⟨lo,mid,top⟩ := FoldRound.Represents.parts a
  have pad (p' : Word) (hp : p' ∈ pads) := (zero p' hp).trans (p.zero p' hp)
  apply LowerLeaf.query_eq
  intro j hj
  interval_cases j
  · change (t.getReg .x15 <<< (40:ℕ)) ||| (t.getReg .x29 <<< (33:ℕ)) ||| t.getReg .x30 =
      q.words k X 0
    rw [hi,top,fed.r29,e.step,fed.r30,p.hdr]
    exact (liveHeader q _ (roundBound hk)).trans (ChainDigit.header_word q (roundBound hk) X)
  · exact fed.idx.trans p.idx
  · exact fed.r13.trans lo
  · exact fed.r14.trans mid
  · exact pad 0x2020 (by decide)
  · exact pad 0x2028 (by decide)
  · exact pad 0x2030 (by decide)
  · exact pad 0x2038 (by decide)

theorem plainLaw (h : Hash) (q : ChainDigit.Address) (hd : d < LowerLeaf.plain l) :
    MarkLaw l h d (PlainAt q) (plainStep h q) := by
  intro k s t X e hk turn p a
  have bound : d < chains l := by unfold chains; omega
  obtain ⟨w,fed,next,hdr,idx,pad,_⟩ := turn_spec e bound hk turn
  rw [p.query hd e hk a fed] at next
  exact ⟨⟨hdr.trans p.hdr,idx.trans p.idx,fun j hj =>
    (pad j hj).trans (((fed.plainCase hd).2 j hj).trans (p.zero j hj))⟩,next⟩

theorem SuffixRun.plain (run : SuffixRun (plainStep h q) k n X Z) :
    PlainRun h q k n X Z := by
  induction n generalizing k X with
  | zero => exact run
  | succ n ih =>
    rw [SuffixRun] at run
    rw [PlainRun]
    exact ih run

#print axioms plainStep

#print axioms PlainAt.query
#print axioms plainLaw
#print axioms SuffixRun.plain
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
