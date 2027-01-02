import ReaderPaidCylinder2752
import SignLogRetainedBuffer2752
import SignLogRetainedTips2752
import ReaderLinkedLeafRecordSource2752

/-! See ReaderRetainedTipPrefix2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Attached (Layer lower resultPC)
open Alias29.U2752.Signer.Scan.Attached.Route (Picked row cursor)
open Alias29.U2752.LogHeap.Logical.Traverse (cut_avoids_result)
open Alias29.U2752.SignerLog (image)
open Issue (Prefix Endpoint)
open _root_.Uniform2752.Reader.Prep.Measure.Owner (prefix_unique)
open _root_.Uniform2752.Reader.PaidCylinder
  (picked_zero_pair leaf_node_of_low PaidCell paidNodeAt paidNodeAt_of_record paid_covers_with_tip)
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images (Bank)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (rowIndex readTarget successPC)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (treeRun)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.Reuse.Mask.LogRows (Tri leaves fullBlock)
open Verifier.Reference.Selected (tipPacket)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

private theorem selectedResult_le {h : Hash} {l : Layer} {entry a b : MachineState}
    {m n r k : ℕ} {pairs : Lower.Pairs}
    (first : Prefix image h (stop l) entry a m)
    (second : Prefix image h (stop l) entry b n)
    (args : Attached.Inputs l r k pairs a)
    (pcA : a.pc = resultPC l) (oneA : a.getReg .x10 = 1)
    (pcB : b.pc = resultPC l) : n ≤ m := by
  by_contra no
  have later : m < n := Nat.lt_of_not_ge no
  obtain ⟨z, j, tree, _, _, avoids⟩ := cut_avoids_result h args pcA oneA
  have endpoint : Endpoint image (stop l) z := Or.inl (Or.inl tree.pc)
  have within : n ≤ m + j := by
    by_contra outside
    have done := (first.trans tree.path).finish endpoint (Nat.le_of_not_ge outside)
    have count := congrArg Prod.snd (second 0)
    rw [Nat.zero_add, done] at count
    dsimp only at count
    omega
  obtain ⟨s, path, away⟩ := avoids (n - m) (by omega) (by omega)
  have sameLength : Prefix image h (stop l) entry s n := by
    have both := first.trans path
    rwa [show m + (n - m) = n by omega] at both
  have eq := prefix_unique sameLength second
  exact away ((congrArg MachineState.pc eq).trans pcB)

theorem selectedResult_eq {h : Hash} {l : Layer} {entry a b : MachineState}
    {m n r k r' k' : ℕ} {pairs pairs' : Lower.Pairs}
    (first : Prefix image h (stop l) entry a m)
    (second : Prefix image h (stop l) entry b n)
    (argsA : Attached.Inputs l r k pairs a) (argsB : Attached.Inputs l r' k' pairs' b)
    (pcA : a.pc = resultPC l) (oneA : a.getReg .x10 = 1)
    (pcB : b.pc = resultPC l) (oneB : b.getReg .x10 = 1) : a = b := by
  have lengths : n = m :=
    Nat.le_antisymm (selectedResult_le first second argsA pcA oneA pcB)
      (selectedResult_le second first argsB pcB oneB pcA)
  subst n
  exact prefix_unique first second

theorem StageReturn.selectedInputs {x : Paid} {d s t : MachineState} {l : Layer} {pairs : Lower.Pairs}
    (stage : StageReturn x d l s t) (pick : Picked x.p l pairs t) :
    Attached.Inputs l (row x.p l) (cursor x.p l) pairs t ∧
      t.pc = resultPC l ∧ t.getReg .x10 = 1 := by
  obtain ⟨_, _, done, back⟩ := stage.call
  have saved := stage.req.toSaved.move (stage.keep.frame SignerLog.Scan.Offers.extra_safe) done.base
  have cursorAt : t.getMem 0x1908 = HT3.dst (cursor x.p l) :=
    (stage.keep 0x1908 (by decide)).trans stage.req.cursor
  exact ⟨pick.inputs saved cursorAt, back.1.trans (Attached.Route.LowerCall.link l), back.2⟩

variable {x : Paid} {d w z s i : MachineState} {r : Retained x d w z s i}

theorem KeptHead.callback_eq_of_result (head : KeptHead r) {l : Layer} {t : MachineState}
    {k : ℕ} {pairs : Lower.Pairs}
    (run : Prefix image x.h (stop l) (r.lowerStart l) t k)
    (args : Attached.Inputs l (row x.p l) (cursor x.p l) pairs t)
    (pc : t.pc = resultPC l) (one : t.getReg .x10 = 1) :
    t = r.callback l := by
  have pick : Picked x.p l (r.pr.pairs (lower l)) (r.callback l) := by
    cases l with
    | ht2 => exact head.stages.pickTwo
    | ht1 => exact head.stages.pickOne
    | ht0 => exact head.stages.pickZero
  have stage := head.stageAt l
  obtain ⟨_, other⟩ := stage.resultPath
  obtain ⟨inputs, resultAt, succeeded⟩ := stage.selectedInputs pick
  exact selectedResult_eq run other args inputs pc one resultAt succeeded

theorem KeptHead.node_eq_of_result (head : KeptHead r) {l : Layer} {t : MachineState}
    {k : ℕ} {pairs : Lower.Pairs}
    (run : Prefix image x.h (stop l) (r.lowerStart l) t k)
    (args : Attached.Inputs l (row x.p l) (cursor x.p l) pairs t)
    (pc : t.pc = resultPC l) (one : t.getReg .x10 = 1)
    (picked : Picked x.p l pairs t) (Y : Fin 4 → PairWrite.Ends) (triples : r.triples Y) :
    let ptr := Lower.chosen (lower l) (row x.p l) 0 pairs
    LeafAnswer.node (wireIndex l) (evalWithAnswerFn x.h (tipPacket r.a r.wire (wireIndex l) (Y (wireIndex l))).run) =
      BitVec.ofNat 129 (HT3.value (t.getMem ptr) (t.getMem (ptr + 8))) := by
  have eq := head.callback_eq_of_result run args pc one
  subst t
  have pick : Picked x.p l (r.pr.pairs (lower l)) (r.callback l) := by
    cases l with
    | ht2 => exact head.stages.pickTwo
    | ht1 => exact head.stages.pickOne
    | ht0 => exact head.stages.pickZero
  let ptr := Lower.chosen (lower l) (row x.p l) 0 pairs
  have pointer : Lower.chosen (lower l) (row x.p l) 0 (r.pr.pairs (lower l)) = ptr := by
    simp only [ptr, Lower.chosen, picked_zero_pair pick picked]
  let answer := evalWithAnswerFn x.h (tipPacket r.a r.wire (wireIndex l) (Y (wireIndex l))).run
  have low : (LeafAnswer.node (wireIndex l) answer).extractLsb' 0 128 =
      packCell (r.callback l) ptr := by
    have words := head.fromTriples triples l
    change (LeafAnswer.node (wireIndex l) answer).extractLsb' 0 128 =
      packCell (r.callback l) (Lower.chosen (lower l) (row x.p l) 0 (r.pr.pairs (lower l))) at words
    exact words.trans (congrArg (packCell (r.callback l)) pointer)
  let value := HT3.value ((r.callback l).getMem ptr) ((r.callback l).getMem (ptr + 8))
  have fits : value < 2 ^ 128 := by
    have lo := ((r.callback l).getMem ptr).isLt
    have hi := ((r.callback l).getMem (ptr + 8)).isLt
    simp only [value, HT3.value]
    omega
  have packNat : (packCell (r.callback l) ptr).toNat = value := by
    rw [packCell, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt ((r.callback l).getMem ptr).isLt,
      Nat.shiftLeft_eq]
    simp only [value, HT3.value]
    omega
  have numeric := congrArg BitVec.toNat low
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, packNat] at numeric
  exact (leaf_node_of_low (wireIndex l) answer ⟨value,fits⟩ numeric).symm

/-- The matched paid node is the retained selected answer when the post-entry state
is the retained layer start. -/
theorem KeptHead.paidNodeAt_eq_of_entry {D : Finset Query} (hb : Bank.book ⊆ D)
    (head : KeptHead r) (l : Layer) (tagValue : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    {u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (start : o = r.lowerStart l)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o tagValue)
    (hit : (treeRun x.h u l).1.pc = successPC l)
    (v : PaidCell D x.p l → Ans) (all : fullBlock v x.h)
    (q : Fin (leaves (layerNumber l).val)) (rowEq : row x.p l = q.val)
    (Y : Fin 4 → PairWrite.Ends) (triples : r.triples Y) :
    paidNodeAt x.p l tagValue c v q.val =
      some (LeafAnswer.node (wireIndex l)
        (evalWithAnswerFn x.h
          (tipPacket r.a r.wire (wireIndex l) (Y (wireIndex l))).run)) := by
  obtain ⟨record, bids, _, matchR, atTip⟩ :=
    paid_covers_with_tip hb x.p l tagValue c launch entry rfl carry tag hit v all
  obtain ⟨result, pairs, k, kEntry, _, fromEntry, pc, one, args, picked, terminal, _⟩ :=
    atTip q rowEq
  have fromRetained : Prefix image x.h (stop l) (r.lowerStart l) result kEntry := by
    simpa only [← start] using fromEntry
  have answerEq := head.node_eq_of_result fromRetained args pc one picked Y triples
  have paidEq := paidNodeAt_of_record v terminal matchR
  simpa only [rowEq, answerEq] using paidEq

#print axioms selectedResult_eq
#print axioms StageReturn.selectedInputs
#print axioms KeptHead.callback_eq_of_result
#print axioms KeptHead.node_eq_of_result
#print axioms KeptHead.paidNodeAt_eq_of_entry
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
