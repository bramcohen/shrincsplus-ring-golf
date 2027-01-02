import ReaderCanonicalLeafEndpoints2752
import ReaderPaidCylinder2752
import Uniform2752NonceBuilderAcross

/-! The lower builder stores the canonical triples at every leaf. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Tree (seed128)
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical (source)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.U2752.LowerLeaf (seedWords chains)
open _root_.Alias29.U2752.LeafMark (endpointAddr)
open _root_.Uniform2752.Reader.PlaceLayers (treesL leafL idxL plainL chainsL)
open _root_.Uniform2752.Reader.PM.UpperWalk (feedAt)
open _root_.Uniform2752.Reuse.Mask.LogRows (leaves stop endpoint tau storesTri threeWords)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (CoeffAt Scheduled mixed refCo canonicalLeafEndpoint)
open BuilderReplay (reference leafFacts block)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

private theorem sourceOffset (l : Layer) (j b : Fin 3) :
    LowerLeaf.source l (3*j.val+b.val) =
      endpointAddr (LowerLeaf.plain l+6+j.val) + BitVec.ofNat 64 (8*b.val) := by
  fin_cases j <;> fin_cases b <;> cases l <;> decide

private theorem endpointWords (X : Node) :
    (X.extractLsb' 0 64).toNat + 2^64 * (X.extractLsb' 64 64).toNat +
      2^128 * (_root_.Alias29.U2752.Signer.Scan.HT3.word (PairWrite.high X)).toNat = X.toNat := by
  have top : PairWrite.high X = X.toNat / 2^128 := by
    have room := X.isLt
    unfold PairWrite.high
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega
  have word : (_root_.Alias29.U2752.Signer.Scan.HT3.word (PairWrite.high X)).toNat = X.toNat / 2^128 := by
    change (BitVec.ofNat 64 (PairWrite.high X)).toNat = _
    rw [top, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := X.isLt; omega)]
  rw [word]
  simp only [BitVec.toNat_extractLsb', Nat.pow_zero, Nat.div_one]
  omega

theorem Builder.canonicalStores {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    {l : Layer} {h H : Hash} {raw : RawTable} {sk : SecretKey} {o v : MachineState}
    {qs : List Query} (build : Builder h l o v qs)
    (seed : seedWords o = seed128 sk)
    (tree : (o.getReg .x11).toNat < treesL (layerNumber l).val)
    (coeff : CoeffAt sk raw h) (schedule : Scheduled raw H h) (Y : D → Ans)
    (word : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let L := (layerNumber l).val
      let n := (o.getReg .x11).toNat
      Y (endpoint hb L n i j) = feedAt raw H (idxL L n i.val (18+L%2+j.val) (stop L))) :
    storesTri l v (tau hb (layerNumber l).val (o.getReg .x11).toNat Y) := by
  intro i j
  let L := (layerNumber l).val
  let n := (o.getReg .x11).toNat
  let c := LowerLeaf.plain l+6+j.val
  let X := ((reference raw H l (o.getReg .x11) i.val).getD c []).getLastD 0
  have layer : LowerLeaf.layer l = L := by cases l <;> rfl
  have leaf : i.val < LogHeap.Logical.leaves l := by cases l <;> exact i.isLt
  have column : c < chains l := by
    have h := j.isLt
    unfold c chains
    omega
  obtain ⟨_,_,result,words⟩ := build.sourceResult leaf
  rw [seed] at result
  have limit : n < treesL (LowerLeaf.layer l) := by rwa [layer]
  obtain ⟨u,dispatched,ends⟩ := leafFacts coeff schedule limit leaf result
  have last : EndRead u c X := (ends c column).1
  have copy (b : Fin 3) : v.getMem (source i.val (3*j.val+b.val)) =
      u.getMem (endpointAddr c + BitVec.ofNat 64 (8*b.val)) := by
    have hj := j.isLt
    have hb := b.isLt
    have size : 3*j.val+b.val < 9 := by omega
    rw [words _ size, dispatched.output.words _ size, sourceOffset]
  have low := copy 0
  change v.getMem (source i.val (3*j.val+0)) = u.getMem (endpointAddr c + 0) at low
  rw [Nat.add_zero, BitVec.add_zero, last.low] at low
  have middle := copy 1
  change v.getMem (source i.val (3*j.val+1)) = u.getMem (endpointAddr c + 8) at middle
  rw [last.middle] at middle
  have high := copy 2
  change v.getMem (source i.val (3*j.val+2)) = u.getMem (endpointAddr c + 16) at high
  rw [last.high] at high
  unfold threeWords
  rw [low, middle, high, endpointWords]
  have code : c = 18+L%2+j.val := by cases l <;> rfl
  have ref : reference raw H l (o.getReg .x11) i.val =
      evalWithAnswerFn (mixed raw H) (leafL L n i.val (refCo (mixed raw H) L n i.val)) := by
    unfold reference block leafL chainsL
    simp only [Nat.sub_zero, ← layer, builderPlain, chains]
  unfold X
  rw [ref, code]
  exact canonicalLeafEndpoint hb raw H Y L n (by cases l <;> decide) tree i j (word i j)

theorem Entry.canonicalBuilder {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    {x : Paid} {d w u o : MachineState} {l : Layer} {y : ℕ}
    (entry : Entry x d w l y u o) {raw : RawTable} {H : Hash}
    (coeff : CoeffAt x.sk raw x.h) (schedule : Scheduled raw H x.h) (Y : D → Ans)
    (word : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let L := (layerNumber l).val
      let n := treeNumber x.p l
      Y (endpoint hb L n i j) = feedAt raw H (idxL L n i.val (18+L%2+j.val) (stop L))) :
    ∃ v qs, Builder x.h l o v qs ∧
      TaggedLeaf x.h l o (tau hb (layerNumber l).val (treeNumber x.p l) Y) := by
  obtain ⟨seed,tree,limit⟩ := paidRequestBuilderInputs (x := x) entry.req
  obtain ⟨v,b,qs,_,build,lead,out,_⟩ := buildOne x.h entry.req.pc entry.req.base entry.req.link
  refine ⟨v,qs,build,b, v, lead,out,?_⟩
  have limit' : (o.getReg .x11).toNat < treesL (layerNumber l).val := by
    rw [tree]
    exact limit
  have word' : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let L := (layerNumber l).val
      let n := (o.getReg .x11).toNat
      Y (endpoint hb L n i j) = feedAt raw H (idxL L n i.val (18+L%2+j.val) (stop L)) := by
    intro i j
    dsimp only
    rw [tree]
    exact word i j
  have stores := build.canonicalStores hb seed limit' coeff schedule Y word'
  rw [tree] at stores
  exact stores

#print axioms Builder.canonicalStores
#print axioms Entry.canonicalBuilder
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
