import SignLogRetainedOperands2752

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

def foldAddr (q : ChainDigit.Address) : FoldRound.Address :=
  ⟨q.layer,q.tree,q.leaf,q.digit⟩

structure FoldAt (q : ChainDigit.Address) (d : ℕ) (ys : PairWrite.Ends) (s : MachineState) : Prop where
  hdr : s.getReg .x30 = HT3.word q.low
  idx : s.getMem 0x2008 = HT3.word q.tree
  earlier : Earlier s d ys

theorem maskShift (X : Node) (T : FoldRound.Pair) :
    maskOf X T <<< (40:ℕ) =
    FoldRound.mask T ||| (BitVec.ofNat 64 (FoldRound.high X) <<< (40:ℕ)) := by
  unfold maskOf FoldRound.mask FoldRound.high
  split_ifs <;> decide

theorem foldQuery {T : FoldRound.Pair} (p : FoldAt q d ys s)
    (e : AtMark l s 0 d k) (hk : k < rounds l) (a : live s X)
    (fed : Fed l d k s t) (operands : OperandRead t X T) :
    mkQuery 1 le_rfl (LeafMark.packet t) = (foldAddr q).query k X T := by
  obtain ⟨lo,mid,_⟩ := FoldRound.Represents.parts a
  apply LowerLeaf.query_eq
  intro j hj
  interval_cases j
  · change (t.getReg .x15 <<< (40:ℕ)) ||| (t.getReg .x29 <<< (33:ℕ)) ||| t.getReg .x30 =
      (foldAddr q).words k X T 0
    rw [operands.mask,fed.r29,e.step,fed.r30,p.hdr]
    refine (liveHeader q (maskOf X T) (roundBound hk)).trans ?_
    rw [maskShift]
    exact FoldRound.header_word (foldAddr q) (roundBound hk) X T
  · exact fed.idx.trans p.idx
  · exact fed.r13.trans lo
  · exact fed.r14.trans mid
  · exact operands.left0
  · exact operands.left1
  · exact operands.right0
  · exact operands.right1

theorem Earlier.keep (p : Earlier s d ys) (hd : d < chains l)
    (mem : ∀ a : Word, 0x6000 ≤ a.toNat → a.toNat < 0x6210 → t.getMem a = s.getMem a) :
    Earlier t d ys := by
  intro j hj
  have small := (hj.trans hd).trans_le (LowerLeaf.max_chains l)
  have eq (c : Word) (hc : c ∈ ([0,8,16] : List Word)) :
      t.getMem (endpointAddr j + c) = s.getMem (endpointAddr j + c) := by
    obtain ⟨addr,bound⟩ := LowerLeaf.ep_small small hc
    exact mem _ (by omega) (by omega)
  have e := eq 0 (by decide)
  rw [BitVec.add_zero] at e
  have a := p j hj
  exact ⟨e.trans a.low,(eq 8 (by decide)).trans a.middle,(eq 16 (by decide)).trans a.high⟩

theorem foldReady (a : PacketExit l s t) (hd : d < chains l) (hf : f < 4096)
    (leaf : s.getReg .x4 = HT3.word f) (col : s.getReg .x9 = HT3.word d)
    (idx : s.getMem 0x2008 = tree) (p : Earlier s d ys) :
    FoldAt (plainAddr l tree f d) d ys t := by
  have init := plainReady a hd hf leaf col idx
  exact ⟨init.hdr,init.idx,p.keep hd fun b lo _ => a.frame b (by unfold LeafPoly.OutsidePacket; omega)⟩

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

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
