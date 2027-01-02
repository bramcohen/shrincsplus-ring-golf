import ReaderSnapshotFrameCarry2752
import ReaderPosteriorFrameSplice2752

/-! Reduce actual frame readback to the two outcome guards at that frame. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf
open Alias29.Images.Tree (seed128)
open Alias29.U2752 (legacy2752 SignerLog)
open Alias29.Contest (extend)
open Alias29.Digest (Answer)
open Alias29.U2754.Images (request untouched)
open Uniform2752.Digest (pick)
open Uniform2752.Digest.Payment (held)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior
  (decoded decoded_live_frames observedWords frameLive frameDecoder)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Signing SignedRow Menu Supplier ReturnChoice msg_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay (seedEq)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg screened)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (installationSeed request_low)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000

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

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

theorem reference_frame {coin : Draw} (u : Snapshot (domain a Q) coin) (k : Salt × Message) :
    u.reference (bank a Q) (msg k.1 k.2) = observedWords a Q u.posteriorOrdinary k := by
  rw [u.reference_eq_extend (bank a Q)]
  simp only [extend, dif_pos (messages a Q k.1 k.2)]
  refine untouched _ _ _ _ _ _ ?_
  intro p eq
  rw [seedEq] at eq
  have low := request_low (installationSeed 0) p
  rw [eq, msg_low] at low
  omega

theorem frameDecoder_shape (raw : Alias29.U2754.Images.RawTable)
    (h : Tables (domain a Q)) (s : SeedWords) (w : BitVec 256) :
    frameDecoder a Q input raw h s w = none ∨ frameDecoder a Q input raw h s w = some w.toFin := by
  unfold frameDecoder decoderP
  split
  · exact screened_shape _ _
  · split
    · exact screened_shape _ _
    · exact Or.inl rfl

theorem digest_frame_iff {coin : Draw} {V : Type} (u : Snapshot (domain a Q) coin)
    (signing : Signing) (menu : Menu V) (s : SeedWords) (k : Salt × Message) :
    let service := signing.digest menu (u.reference (bank a Q)) k
    let posterior := frameDecoder a Q input u.raw u.posteriorOrdinary s
      (observedWords a Q u.posteriorOrdinary k)
    service = posterior ↔ service.isSome = posterior.isSome := by
  intro service posterior
  constructor
  · intro h
    exact congrArg Option.isSome h
  · intro same
    let w := observedWords a Q u.posteriorOrdinary k
    have hs : service = none ∨ service = some w.toFin := by
      change signing.digest menu (u.reference (bank a Q)) k = none ∨
        signing.digest menu (u.reference (bank a Q)) k = some w.toFin
      rw [← u.reference_frame a Q k]
      exact digest_shape signing menu (u.reference (bank a Q)) k
    have hd : posterior = none ∨ posterior = some w.toFin :=
      frameDecoder_shape a Q input u.raw u.posteriorOrdinary s w
    rcases hs with ser | ser <;> rcases hd with dec | dec <;> simp_all

theorem service_candidate_frame {coin : Draw} (u : Snapshot (domain a Q) coin)
    (i : Fin (decoded a Q input).N)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (game : Game Answer) (shell : Panel SignerLog.sub.sizes Empty)
    (tree : Raw SignerLog.sub.sizes Bool) (rule : ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (on : frameLive a Q input u.posteriorOrdinary ((decoded a Q input).dec u.raw u.posteriorOrdinary i).1 = true)
    (guards :
      let x := (decoded a Q input).dec u.raw u.posteriorOrdinary i
      let r := posteriorRowWith a Q input u x owner baseMenu game shell tree rule
      (r.signing.digest r.menu (u.reference (bank a Q)) k).isSome =
        (frameDecoder a Q input u.raw u.posteriorOrdinary x.1
          (observedWords a Q u.posteriorOrdinary k)).isSome) :
    let x := (decoded a Q input).dec u.raw u.posteriorOrdinary i
    let r := posteriorRowWith a Q input u x owner baseMenu game shell tree rule
    r.signing.shell.selector (k, r.signing.digest r.menu (u.reference (bank a Q)) k) =
      observedWords a Q u.posteriorOrdinary k := by
  intro x r
  obtain ⟨fib, option, read⟩ := decoded_live_frames a Q input u.raw u.posteriorOrdinary i on
  have same := (digest_frame_iff a Q input u r.signing r.menu x.1 k).mpr guards
  have select : r.signing.shell.selector = fib := by
    change (match x.2.2.2.2 with | none => shell | some selector => {shell with selector := selector}).selector = fib
    change x.2.2.2.2 = some fib at option
    rw [option] <;> rfl
  rw [select, same]
  exact read k

#print axioms digest_frame_iff
#print axioms service_candidate_frame

end
end Uniform2752.Reader.Prep.Measure.Snapshot
