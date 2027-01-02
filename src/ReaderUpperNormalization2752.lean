import ReaderPosteriorTables2752
import Uniform2752NonceUndoWalk

/-! Finite upper normalization, independently of the later paid-decision interpretation.
See ReaderUpperNormalization2752. -/
namespace Uniform2752.Reader.ConcreteKernel.UpperNormalization
open Finset ShrincsGolf
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.PacketClassifier (classify_msg)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Uniform2752.Reader.PlaceLayers (allSched allSched_cls cls clsK total)
open _root_.Uniform2752.Reader.PM.UpperWalk
  (bank distinguishedAt feedAt mix movedClass rawRef referenceAt sameMove step unmove undo undoPlaced)
open _root_.Uniform2752.Reader.Prep.Measure (Snapshot spare)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book allSched total

variable {D : Finset Query}

def undoTable (raw : RawTable) (h : Tables D) : Tables D :=
  fun q => extend D ∅ h (unmove raw (extend D ∅ h) q.val)

def placeTable (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (raw : RawTable) (z : Tables D) : Tables D :=
  let u : Snapshot D (spare Unit) := ⟨raw, fun _ => 0, fun q => some (z q)⟩
  fun q => if (cls q.val).isSome then u.placed hb q.val else z q

theorem place_undo (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (raw : RawTable) (h : Tables D) :
    placeTable hb raw (undoTable raw h) = h := by
  let H := extend D ∅ h
  funext q
  change (if (cls q.val).isSome then (undo raw H D).placed hb q.val else undoTable raw h q) = h q
  cases classAt : cls q.val with
  | none =>
    simp [classAt, undoTable, unmove, extend, q.property]
  | some k =>
    have classified : (cls q.val).isSome = true := by simp [classAt]
    rw [if_pos classified]
    exact (undoPlaced raw H hb q.val k classAt).trans (by simp [H, extend, q.property])

def undoEquiv (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (raw : RawTable) : Equiv.Perm (Tables D) where
  toFun := undoTable raw
  invFun := placeTable hb raw
  left_inv := place_undo hb raw
  right_inv := by
    have left : Function.LeftInverse (placeTable hb raw) (undoTable raw) := place_undo hb raw
    have onto : Function.Surjective (undoTable raw : Tables D → Tables D) :=
      Finite.injective_iff_surjective.mp left.injective
    intro z
    obtain ⟨h, rfl⟩ := onto z
    rw [place_undo]

theorem undo_place (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (raw : RawTable) (z : Tables D) :
    undoTable raw (placeTable hb raw z) = z :=
  (undoEquiv hb raw).apply_symm_apply z

theorem undoTable_unclassified (raw : RawTable) (h : Tables D) (q : ↥D)
    (off : cls q.val = none) : undoTable raw h q = h q := by
  simp [undoTable, unmove, off, extend, q.property]

theorem msg_unclassified {q : Query} (held : q ∈ msgCoordinates) : cls q = none := by
  obtain ⟨rm, _, rfl⟩ := mem_image.mp held
  rw [cls, classify_msg] <;> rfl

private theorem mix_splice (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (raw : RawTable) (h : Tables D)
    (dummy : ↥msgCoordinates → BitVec 256) :
    mix (rawRef raw) (extend D ∅ (spliceMsg h dummy)) = mix (rawRef raw) (extend D ∅ h) := by
  funext q
  cases classAt : cls q with
  | none => simp [mix, classAt]
  | some k =>
    have off : q ∉ msgCoordinates := by
      intro held
      rw [msg_unclassified held] at classAt
      cases classAt
    have inside := hb (bank (step classAt))
    simp [mix, classAt, extend, inside, spliceMsg, off]

private theorem unmove_off_message (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (raw : RawTable) (H : Hash)
    {q : Query} (off : q ∉ msgCoordinates) : unmove raw H q ∉ msgCoordinates := by
  cases classAt : cls q with
  | none => simpa only [unmove, classAt] using off
  | some k =>
    have moved : cls (unmove raw H q) = some k := by
      rw [sameMove raw H hb q]
      exact movedClass raw H hb q k classAt
    intro held
    rw [msg_unclassified held] at moved
    cases moved

theorem undoTable_splice (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (raw : RawTable) (h : Tables D)
    (dummy : ↥msgCoordinates → BitVec 256) :
    undoTable raw (spliceMsg h dummy) = spliceMsg (undoTable raw h) dummy := by
  funext q
  by_cases held : q.val ∈ msgCoordinates
  · simp [undoTable, unmove, msg_unclassified held, extend, q.property, spliceMsg, held]
  · let p := unmove raw (extend D ∅ h) q.val
    have same : unmove raw (extend D ∅ (spliceMsg h dummy)) q.val = p := by
      simp only [p, unmove, mix_splice hb raw h dummy]
    rw [spliceMsg, dif_neg held]
    change extend D ∅ (spliceMsg h dummy)
      (unmove raw (extend D ∅ (spliceMsg h dummy)) q.val) = extend D ∅ h p
    rw [same]
    by_cases inside : p ∈ D
    · have off : p ∉ msgCoordinates := unmove_off_message hb raw (extend D ∅ h) held
      simp only [extend, dif_pos inside, spliceMsg, dif_neg off]
    · simp only [extend, dif_neg inside]

theorem placeTable_splice (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (raw : RawTable) (z : Tables D)
    (dummy : ↥msgCoordinates → BitVec 256) :
    placeTable hb raw (spliceMsg z dummy) = spliceMsg (placeTable hb raw z) dummy := by
  apply (undoEquiv hb raw).injective
  change undoTable raw (placeTable hb raw (spliceMsg z dummy)) =
    undoTable raw (spliceMsg (placeTable hb raw z) dummy)
  rw [undo_place, undoTable_splice hb, undo_place]

theorem undoTable_msgWords (raw : RawTable) (h : Tables D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D) :
    msgWords present (undoTable raw h) = msgWords present h := by
  funext rm
  have held : msg rm.1 rm.2 ∈ msgCoordinates := mem_image.mpr ⟨rm, mem_univ _, rfl⟩
  simp [msgWords, undoTable, unmove, msg_unclassified held, extend, present rm]

theorem undoTable_at_distinguished (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (raw : RawTable) (h : Tables D)
    (k : ℕ) (hk : k < total) (inside : (allSched 0).d0 k ∈ D) :
    undoTable raw h ⟨(allSched 0).d0 k, inside⟩ = feedAt raw (extend D ∅ h) k := by
  let H := extend D ∅ h
  have classAt : cls ((allSched 0).d0 k) = some k :=
    (congrFun (allSched_cls 0).symm _).trans ((allSched 0).hd0 k hk)
  change H (unmove raw H ((allSched 0).d0 k)) = feedAt raw H k
  rw [← referenceAt raw H hb _ k classAt]
  exact distinguishedAt raw H hb k hk

#print axioms place_undo
#print axioms undoEquiv
#print axioms undo_place
#print axioms undoTable_unclassified
#print axioms msg_unclassified
#print axioms undoTable_splice
#print axioms placeTable_splice
#print axioms undoTable_msgWords
#print axioms undoTable_at_distinguished
end
end Uniform2752.Reader.ConcreteKernel.UpperNormalization
