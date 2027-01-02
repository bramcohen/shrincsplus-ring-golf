import SignLogRetainedPlainLaw2752

noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false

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

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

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

def maskOf (X : Node) (T : FoldRound.Pair) : Word :=
  HT3.word (FoldRound.high X + 2*FoldRound.high T.1 + 4*FoldRound.high T.2)

theorem maskParts (X L R : Node) :
    HT3.word (FoldRound.high X) ||| (HT3.word (PairWrite.high L) <<< (1:ℕ)) |||
      (HT3.word (PairWrite.high R) <<< (2:ℕ)) = maskOf X (L,R) := by
  simp only [maskOf,FoldRound.high,PairWrite.high]
  split_ifs <;> decide

structure OperandRead (w : MachineState) (X : Node) (T : FoldRound.Pair) : Prop where
  mask : w.getReg .x15 = maskOf X T
  left0 : w.getMem 0x2020 = T.1.extractLsb' 0 64
  left1 : w.getMem 0x2028 = T.1.extractLsb' 64 64
  right0 : w.getMem 0x2030 = T.2.extractLsb' 0 64
  right1 : w.getMem 0x2038 = T.2.extractLsb' 64 64

def Earlier (s : MachineState) (d : ℕ) (ys : PairWrite.Ends) : Prop :=
  ∀ j, j < d → EndRead s j (ys j)

theorem readPair (a : live s X) (p : Earlier s d ys) (fold : LowerLeaf.Folded l j s t)
    (left : j < d) (right : padded l j = false → j+1 < d) :
    OperandRead t X (ys j,PairWrite.right ys j (padded l j)) := by
  have hi := (FoldRound.Represents.parts a).2.2
  have L := p j left
  cases pad : padded l j with
  | true =>
    change OperandRead t X (ys j,0)
    refine ⟨?_,fold.left0.trans L.low,fold.left1.trans L.middle,?_,?_⟩
    · rw [fold.mask,LowerFold.combined,if_pos pad,LowerFold.firstHigh,hi,L.high,
        ← maskParts]
      simp only [show HT3.word (PairWrite.high 0) <<< (2:ℕ) = 0 by rfl,BitVec.or_zero]
    · rw [fold.right0,if_pos pad] <;> rfl
    · rw [fold.right1,if_pos pad] <;> rfl
  | false =>
    have R := p (j+1) (right pad)
    change OperandRead t X (ys j,ys (j+1))
    have next8 : endpointAddr j + 32 = endpointAddr (j+1) + 8 := LowerLeaf.ep_add j 8
    have next16 : endpointAddr j + 40 = endpointAddr (j+1) + 16 := LowerLeaf.ep_add j 16
    refine ⟨?_,fold.left0.trans L.low,fold.left1.trans L.middle,?_,?_⟩
    · rw [fold.mask,LowerFold.combined,if_neg (by rw [pad]; decide),LowerFold.firstHigh,
        hi,L.high,next16,R.high]
      exact maskParts X (ys j) (ys (j+1))
    · rw [fold.right0,if_neg (by rw [pad]; decide),LowerLeaf.ep24]
      exact R.low
    · rw [fold.right1,if_neg (by rw [pad]; decide),next8]
      exact R.middle

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
