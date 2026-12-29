import Uniform2752ReaderObservedTags
import Uniform2752ReaderSource

/-! Use the reader slot selected by the same live tag. The input
scan is fixed by the leaf, before either fresh product. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Machine.Completion (onePair)
open ShrincsGolfCandidate.CodeW
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 400000
set_option exponentiation.threshold 10000
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Machine.Completion (jointSample massAt joint_atom_law)
open Strong2754.Fresh
open BranchDraw
open _root_.Uniform2752.Machine (Replica)
open _root_.Uniform2752.Machine.Completion (Augmented)

open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Strong2754.Physical (decoderP)
open Census Batch

variable {K Z I J : Type} [Fintype Z] [DecidableEq K]
    (leaf : Leaves K Z) (F : K → Failures) (scan : Z → Scan)

def leafDecoder (z : Z) := decoderP point2752 (scan z) (F (leaf.key z))

def readerTags := leaf.drawn (fun k => usable (F k)) (leafDecoder leaf F scan)

theorem live_usable (k : K) (h : (readerTags leaf F scan).live k) : usable (F k) := h.1

theorem live_full (k : K) (h : usable (F k)) (hp : 0 < (readerTags leaf F scan).mass k) :
    (readerTags leaf F scan).live k := ⟨h,hp⟩

variable (Q : ℕ) (slot : Option (readerTags leaf F scan).B → Slot (Q-2))
    (agrees : ∀ b, (slot (some b)).input = scan b.val.1)

include agrees in
theorem slot_law (b : (readerTags leaf F scan).B) :
    optionsAt F (readerTags leaf F scan) Q slot b =
      decodeLaw (leafDecoder leaf F scan b.val.1) := by
  rw [optionsAt, agrees]
  rfl

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (loc : ∀ i j, L (i,j) → Z)
    (r : ∀ z, Replica (SF (leafDecoder leaf F scan z)))
    (s : ∀ t, Replica (BranchDraw.law leaf (fun k => usable (F k)) (leafDecoder leaf F scan) t))
    (freq : ∀ z, Pr[= z | jointSample L loc] = ENNReal.ofReal (leaf.p z : ℝ))
    (C : (I × Uniform2754.Compiler.Tape (Q-2)) × J → Type) [∀ z, Fintype (C z)]
    (index : ∀ i d j, C ((i,d),j) ≃
      Population leaf (fun k => usable (F k)) (leafDecoder leaf F scan) L r s (i,j))

include freq agrees in
theorem slot_joint (k : K) (b : (readerTags leaf F scan).B) (v : ReaderAtom (Q-2)) :
    let T := readerTags leaf F scan
    let ok := fun k => usable (F k)
    let dec := leafDecoder leaf F scan
    let pop := Population leaf ok dec L r s
    let obs := observation leaf ok dec L loc r s
    castQ (onePair C (fun e j c =>
      leaf.key (loc e.1 j (index e.1 e.2 j c).1.1) = k ∧
      selectedTag leaf ok dec pop obs C index e j c = some b ∧
      selectedAtom leaf ok dec pop obs C index e j c = v)) ≤
      castQ (if T.tagKey b = k then T.w b else 0) *
        Pr[= v | atomLaw (Q-2) (gameAt F T Q slot (live_usable leaf F scan) b)
          (optionsAt F T Q slot b)] := by
  dsimp only
  rw [slot_law leaf F scan Q slot agrees]
  exact observed_joint leaf (fun k => usable (F k)) (leafDecoder leaf F scan) L loc r s freq C index k b
    (gameAt F (readerTags leaf F scan) Q slot (live_usable leaf F scan) b) v

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
