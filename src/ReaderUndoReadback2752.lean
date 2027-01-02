import ReaderUndoDecoder2752

/-! ReaderUndoDecoder2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.Contest (extend)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Uniform2752.Reader.PM (quarter_book)
open _root_.Uniform2752.Reader.QuarterShift (phiShiftEquiv)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (msg_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized mixed keptScan)
open _root_.Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open _root_.Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Uniform2752.Reader.Program (queryList)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open DirectColumn (SeedWords SaltWords)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab msg)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000

open Uniform2752.Reader.PM.UpperWalk (undo)

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Signing SignedRow Menu)
open Short2755.Primary.RootGame.Alias29.External.Projection (screened)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
  (Tables)

open Uniform2752.Digest (pick)
open Uniform2752.Digest.Payment (held)

private theorem screened_shape {A : Type} (f : A → Bool) (x : A) :
    screened f x = none ∨ screened f x = some x := by
  unfold screened
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem digest_shape {V : Type} (r : Signing) (menu : Menu V) (H : Hash)
    (k : Salt × Message) :
    r.digest menu H k = none ∨ r.digest menu H k = some (H (msg k.1 k.2)).toFin := by
  unfold Signing.digest
  dsimp only
  cases e : pick (_root_.Alias29.U2752.Signer.TopTokens.mark r.pair) (H (msg k.1 k.2)) with
  | none => simp [e]
  | some p =>
    simp only [e, Option.bind_some]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

theorem inverse_digest (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords)
    {V : Type} (r : Signing) (menu : Menu V)
    (pair : r.pair = (normalized raw (extend (domain a Q) ∅ h)).getD (0,0))
    (accepted : ∀ p, r.accepted p ↔
      p ∈ _root_.Uniform2752.Reader.Prep.Measure.Snapshot.FrameDigest.keep (rowDecisions a Q input (inverseTable a Q raw h) s))
    (on : inverseLive a Q input raw h s = true) (k : Salt × Message) :
    r.digest menu (extend (domain a Q) ∅ h) k =
      inverseDecoder a Q input raw h s (observedWords a Q h k) := by
  let H := extend (domain a Q) ∅ h
  let w := observedWords a Q h k
  let f := rowDecisions a Q input (inverseTable a Q raw h) s
  have ok : usable f := by
    simpa only [inverseLive,frameLive,decide_eq_true_eq] using on
  have word : H (msg k.1 k.2) = w := by
    simp only [H,w,observedWords,extend,dif_pos (messages a Q k.1 k.2)]
  have carry : carryOfTop raw h = _root_.Uniform2752.Reader.Prep.Measure.Snapshot.FrameDigest.pairCarry r.pair := by
    rw [pair,carryOfTop_eq_pair,SignedRow.clean_normalized] <;> rfl
  have same : (r.digest menu H k).isSome = (inverseDecoder a Q input raw h s w).isSome := by
    rw [_root_.Uniform2752.Reader.Prep.Measure.Snapshot.FrameDigest.eq_true_iff_eq,_root_.Uniform2752.Reader.Prep.Measure.Snapshot.FrameDigest.signing_isSome_iff_pick,word,
      inverseDecoder,carry,_root_.Uniform2752.Reader.Prep.Measure.Snapshot.FrameDigest.decoder_isSome_iff_pick]
    apply (_root_.Uniform2752.Reader.Prep.Measure.Snapshot.FrameDigest.agree_iff_at_pick _ _).mpr
    intro p _
    rw [_root_.Uniform2752.Reader.Prep.Measure.Snapshot.FrameDigest.allowed_iff_usable_keep,accepted]
    exact ⟨fun yes => ⟨ok,yes⟩,And.right⟩
  have hs := digest_shape r menu H k
  rw [word] at hs
  have hd : inverseDecoder a Q input raw h s w = none ∨
      inverseDecoder a Q input raw h s w = some w.toFin := by
    unfold inverseDecoder decoderP
    split
    · exact screened_shape _ _
    · split
      · exact screened_shape _ _
      · exact Or.inl rfl
  change r.digest menu H k = inverseDecoder a Q input raw h s w
  rcases hs with ser | ser <;> rcases hd with dec | dec <;>
    rw [ser,dec] at same ⊢ <;> first | rfl | contradiction

#print axioms inverse_digest

end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (undoKeep undo_prefixMask)
open PopulationScope (domain bank sites trials messages)

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} (a : Adversary size) (Q : ℕ) {R : Type} [Fintype R]
    [MemberTab (Member F T a (domain a Q) R) (domain a Q)]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a (domain a Q) R))
    (f : OwnerInputs (Member F T a (domain a Q) R))

open _root_.Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Short2755.Primary.RootGame.Counter92 (Salt)

theorem undoData_readback (t : Member F T a (domain a Q) R)
    (i : Fin (inverseDecoded a Q input).N)
    (seed : (d.row t).seed = ((inverseDecoded a Q input).dec t.val.2.1.1 (MemberTab.tab t) i).1)
    (on : inverseLive a Q input t.val.2.1.1 (MemberTab.tab t) (d.row t).seed = true) :
    let x := (inverseDecoded a Q input).dec t.val.2.1.1 (MemberTab.tab t) i
    let r := paidOrderedRows (undoData a Q input d f) (offerInputs input f) (bank a Q) Q t
    ∃ fib, x.2.2.2.2 = some fib ∧ ∀ k : Salt × Message,
      fib (k, r.signing.digest r.menu (ordinaryHash t) k) = observedWords a Q (MemberTab.tab t) k := by
  intro x r
  have live : inverseLive a Q input t.val.2.1.1 (MemberTab.tab t) x.1 = true := seed ▸ on
  obtain ⟨fib,eq,read⟩ := inverseDecoded_live_frames a Q input t.val.2.1.1 (MemberTab.tab t) i live
  refine ⟨fib,eq,?_⟩
  intro k
  have same := inverse_digest a Q input t.val.2.1.1 (MemberTab.tab t) (d.row t).seed
    r.signing r.menu rfl (fun _ => Iff.rfl) on k
  rw [seed] at same
  unfold ordinaryHash
  rw [same]
  exact read k

#print axioms undoData_readback
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
