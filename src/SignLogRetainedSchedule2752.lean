import SignLogRetainedPlainLaw2752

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

theorem lowerLayer (l : Layer) : LowerFold.row l = layer (wireIndex l).val := by
  cases l <;> rfl

theorem lowerRounds (l : Layer) : LowerFold.rounds l = rounds l := by cases l <;> rfl

theorem lowerPlain (l : Layer) : (layer (wireIndex l).val).plain = LowerLeaf.plain l := by
  cases l <;> rfl

theorem lowerSlot (l : Layer) (i : Fin 9) (k : ℕ) :
    LowerFold.slot l i.val k = (layer (wireIndex l).val).schedule i (rounds l-1-k) := by
  have fin : Fin.ofNat 9 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [LowerFold.slot,lowerLayer,lowerRounds,fin]

theorem lowerLeft (l : Layer) (p : ℕ) :
    VerifyChains.Fold.left (LowerFold.row l) p = PairWrite.used (PairWrite.oddRow (wireIndex l)) p := by
  have shape : (LowerFold.row l).plain = 12 ∨ (LowerFold.row l).plain = 13 := by
    cases l <;> decide
  unfold VerifyChains.Fold.left Row.pairs PairWrite.used PairWrite.oddRow
  rw [← lowerLayer]
  rcases shape with eq|eq <;> rw [eq] <;> simp <;> split_ifs <;> omega

theorem lowerPad (i : Fin 9) (hk : k < rounds l) :
    padded l (firstIndex l i.val k) =
      PairWrite.padding (PairWrite.oddRow (wireIndex l)) (LowerFold.slot l i.val k) := by
  obtain ⟨_,_,_,_,_,pad⟩ := LowerFold.selected (l := l) i.isLt
    (show k < LowerFold.rounds l by rw [lowerRounds]; exact hk)
  have shape : (LowerFold.row l).plain = 12 ∨ (LowerFold.row l).plain = 13 := by
    cases l <;> decide
  apply Bool.eq_iff_iff.mpr
  rw [pad,PairWrite.padding,PairWrite.oddRow,← lowerLayer]
  unfold Row.pairs
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  omega

theorem lowerPair (i : Fin 9) (ys : PairWrite.Ends) (hk : k < rounds l) :
    Absorb.pair (wireIndex l) ys ((layer (wireIndex l).val).schedule i (rounds l-1-k)) =
      (ys (firstIndex l i.val k),
        PairWrite.right ys (firstIndex l i.val k) (padded l (firstIndex l i.val k))) := by
  rw [← lowerSlot,lowerPad i hk]
  unfold firstIndex
  rw [lowerLeft]
  rfl

#print axioms lowerLayer
#print axioms lowerRounds
#print axioms lowerPlain
#print axioms lowerSlot
#print axioms lowerLeft
#print axioms lowerPad
#print axioms lowerPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
