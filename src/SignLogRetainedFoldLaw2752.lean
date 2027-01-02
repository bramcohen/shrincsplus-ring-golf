import SignLogRetainedFold2752

/-! See SignLogRetainedFold2752.md. -/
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
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
open Verifier
open LowerFold (firstIndex padded)
variable {i : Fin 9} {ys : PairWrite.Ends}

def foldStep (h : Hash) (l : Layer) (i : Fin 9) (ys : PairWrite.Ends) (q : ChainDigit.Address)
    (k : ℕ) (X : Node) :=
  FoldRound.result (h (Absorb.query (wireIndex l) i ys (foldAddr q) k (rounds l-1-k) X))

theorem foldLaw (h : Hash) (q : ChainDigit.Address) (ys : PairWrite.Ends)
    (pos : d = LowerLeaf.plain l + i.val) :
    MarkLaw l h d (FoldAt q d ys) (foldStep h l i ys q) := by
  intro k s t X e hk turn p a
  have bound : d < chains l := by unfold chains; omega
  obtain ⟨w,fed,next,hdr,idx,_,mem⟩ := turn_spec e bound hk turn
  have fold := fed.foldCase (by omega)
  rw [show d - LowerLeaf.plain l = i.val by omega] at fold
  obtain ⟨pair,lt,rt⟩ := fold
  have read := readPair a p.earlier pair lt rt
  refine ⟨⟨hdr.trans p.hdr,idx.trans p.idx,p.earlier.keep bound mem⟩,?_⟩
  unfold foldStep Absorb.query
  rw [lowerPair i ys hk,← foldQuery p e hk a fed read]
  exact next

theorem SuffixRun.filled (run : SuffixRun (foldStep h l i ys q) k n X Z)
    (sum : k+n = rounds l) : Filled h (wireIndex l) i ys (foldAddr q) k n X Z := by
  induction n generalizing k X with
  | zero => exact run
  | succ n ih =>
    rw [SuffixRun] at run
    rw [Filled]
    have step : foldStep h l i ys q k X =
        FoldRound.result (h (Absorb.query (wireIndex l) i ys (foldAddr q) k n X)) := by
      unfold foldStep
      rw [show rounds l-1-k = n by omega]
    rw [step] at run
    exact ih run (by omega)

#print axioms foldStep

#print axioms foldLaw
#print axioms SuffixRun.filled
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
