import Uniform2752NonceBuilderStart
import SignLogRetainedFoldLaw2752
import SignLogRetainedTopQuery2752

/-! Both packet forms with arbitrary difference flag. See ReaderBuilderPacket2752. -/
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
variable {i : Fin 9} {ys : Ends}

open Alias29.Images.FieldTree (chainNodeOf packHdr0 hiMaskOf nodeHiBit wireF wireFold)
open Uniform2752.Reader.PlaceLayers (plainL widthL pairL stepL)
variable {flag : Word} {es : List Node}

theorem PlainAt.queryFlag (p : PlainAt q s) (hd : d < LowerLeaf.plain l)
    (e : AtMark l s flag d k) (hk : k < rounds l) (a : live s X)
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

theorem foldQueryFlag {T : FoldRound.Pair} (p : FoldAt q d ys s)
    (e : AtMark l s flag d k) (hk : k < rounds l) (a : live s X)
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

theorem wireSingle (b y f j k : ℕ) (X : Node) :
    wireF b y f j k X = ChainDigit.Address.query ⟨b,y,f,j⟩ k X := by
  apply TopChain.oneBlock
  intro w hw
  interval_cases w
  · have mask : hiMaskOf [X] = nodeHiBit X := by simp [hiMaskOf]
    change packHdr0 0 0 b f j k (hiMaskOf [X]) = _
    rw [mask]
    simp only [packHdr0,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] <;> rfl
  all_goals rfl

theorem wireTriple (b y f j k : ℕ) (X : Node) (p : Node × Node) :
    wireFold b y f j k X p = FoldRound.Address.query ⟨b,y,f,j⟩ k X p := by
  apply TopChain.oneBlock
  intro w hw
  interval_cases w
  · have mask : hiMaskOf [X,p.1,p.2] =
        nodeHiBit X + 2 * nodeHiBit p.1 + 4 * nodeHiBit p.2 := by simp [hiMaskOf]; ring
    change packHdr0 0 0 b f j k (hiMaskOf [X,p.1,p.2]) = _
    rw [mask]
    simp only [packHdr0,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] <;> rfl
  all_goals rfl

theorem builderWidth (l : Layer) (d : ℕ) :
    widthL (LowerLeaf.layer l) d = rounds l + 1 := by
  cases l <;> simp [widthL,LowerLeaf.layer,rounds,LowerLeaf.width]

theorem builderPlain (l : Layer) :
    plainL (LowerLeaf.layer l) = LowerLeaf.plain l := by cases l <;> rfl

theorem builderPair (l : Layer) (es : List Node) (p : ℕ) :
    VerifyChains.Fold.fromList (layer (wireIndex l).val) es p =
      Absorb.pair (wireIndex l) (TopChain.table es) p := by
  have pad : (p < (LowerFold.row l).pairs ∧ (LowerFold.row l).plain ≤ 2*p+1) ↔
      PairWrite.padding (PairWrite.oddRow (wireIndex l)) p = true := by
    have shape : (LowerFold.row l).plain = 12 ∨ (LowerFold.row l).plain = 13 := by
      cases l <;> decide
    unfold PairWrite.padding PairWrite.oddRow Row.pairs
    rw [← lowerLayer]
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    omega
  unfold VerifyChains.Fold.fromList VerifyChains.Fold.table Absorb.pair
  rw [← lowerLayer,lowerLeft]
  simp only [pad,PairWrite.right,TopChain.table]

theorem builderFold (i : Fin 9) (es : List Node) (pos : d = LowerLeaf.plain l + i.val)
    (hk : k < rounds l) :
    pairL (LowerLeaf.layer l) d k es =
      (TopChain.table es (firstIndex l i.val k),
        PairWrite.right (TopChain.table es) (firstIndex l i.val k)
          (padded l (firstIndex l i.val k))) := by
  have ix : (⟨(d - plainL (LowerLeaf.layer l)) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = i := by
    apply Fin.ext
    simp only [builderPlain]
    rw [show d - LowerLeaf.plain l = i.val by omega,Nat.mod_eq_of_lt i.isLt]
  have lev : LowerLeaf.layer l = (wireIndex l).val := by cases l <;> rfl
  rw [pairL,ix,builderWidth,show rounds l + 1 - 2 - k = rounds l - 1 - k by omega,
    lev,builderPair,lowerPair i _ hk]

def PacketAt (l : Layer) (tree : Word) (f d : ℕ) (es : List Node)
    (s : MachineState) : Prop :=
  FoldAt (plainAddr l tree f d) d (TopChain.table es) s ∧
    (d < LowerLeaf.plain l → PlainAt (plainAddr l tree f d) s)

theorem PacketAt.ready (a : PacketExit l s t) (hd : d < chains l) (hf : f < 4096)
    (leaf : s.getReg .x4 = HT3.word f) (col : s.getReg .x9 = HT3.word d)
    (idx : s.getMem 0x2008 = tree) (p : Earlier s d (TopChain.table es)) :
    PacketAt l tree f d es t :=
  ⟨foldReady a hd hf leaf col idx p,fun _ => plainReady a hd hf leaf col idx⟩

theorem PacketAt.turn (p : PacketAt l tree f d es s) (hd : d < chains l)
    (e : AtMark l s flag d k) (hk : k < rounds l) (a : live s X)
    (turn : Turn l h flag d k s t) :
    PacketAt l tree f d es t ∧
      live t (chainNodeOf (h (stepL (LowerLeaf.layer l) tree.toNat f d k es X))) := by
  obtain ⟨w,fed,next,hdr,idx,pad,mem⟩ := turn_spec e hd hk turn
  refine ⟨⟨⟨hdr.trans p.1.hdr,idx.trans p.1.idx,p.1.earlier.keep hd mem⟩,?_⟩,?_⟩
  · intro small
    have old := p.2 small
    exact ⟨hdr.trans old.hdr,idx.trans old.idx,fun j hj =>
      (pad j hj).trans (((fed.plainCase small).2 j hj).trans (old.zero j hj))⟩
  · rw [stepL,builderPlain]
    by_cases small : d < LowerLeaf.plain l
    · rw [if_pos small,wireSingle]
      rw [(p.2 small).queryFlag small e hk a fed] at next
      exact next
    · let z : Fin 9 := ⟨d - LowerLeaf.plain l,by unfold chains at hd; omega⟩
      have pos : d = LowerLeaf.plain l + z.val := by dsimp [z]; omega
      have fold := fed.foldCase (by omega)
      rw [show d - LowerLeaf.plain l = z.val from rfl] at fold
      obtain ⟨pair,lt,rt⟩ := fold
      have read := readPair a p.1.earlier pair lt rt
      rw [foldQueryFlag p.1 e hk a fed read] at next
      rw [if_neg small,builderFold z es pos hk,wireTriple]
      exact next

#print axioms PlainAt.queryFlag
#print axioms foldQueryFlag
#print axioms wireSingle
#print axioms wireTriple
#print axioms builderWidth
#print axioms builderPlain
#print axioms builderPair
#print axioms builderFold
#print axioms PacketAt.ready
#print axioms PacketAt.turn
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
