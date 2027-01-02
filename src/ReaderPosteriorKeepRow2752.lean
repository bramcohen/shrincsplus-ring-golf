import ReaderSnapshotFrameOutcome2752
import ReaderPosteriorPrefixMask2752

/-! ReaderPosteriorKeepRow2752. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf
open Alias29.Images.Tree (seed128)
open Alias29.U2752 (legacy2752)
open Alias29.Contest (extend)
open Alias29.Digest (Answer)
open Alias29.U2754.Images (request untouched)
open Uniform2752.Digest (pick)
open Uniform2752.Reader.PlaceLayers (allSched total)
open Uniform2752.Digest.Payment (held)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows
  (clearAt mem_keep_decisions_iff ownerCarry)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior
  (decoded decoded_live_frames observedWords frameLive frameDecoder Payload rowDecisions
    carry_shift shift)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Signing SignedRow Menu msg_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay (seedEq)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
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

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

open FrameDigest (pairCarry)

def posteriorKeepRow {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier.Var)
    (game : Game Answer) (shell : Panel _root_.Alias29.U2752.SignerLog.sub.sizes Empty)
    (tree : Raw _root_.Alias29.U2752.SignerLog.sub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule) : SignedRow _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier.Var :=
  let r := posteriorRowWith a Q input u x owner menu game shell tree rule
  let f := rowDecisions a Q input u.posteriorOrdinary x.1
  {r with signing := {r.signing with accepted := fun p => p ∈ FrameDigest.keep f}}

theorem posteriorKeepRow_prefix {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier.Var)
    (game : Game Answer) (shell : Panel _root_.Alias29.U2752.SignerLog.sub.sizes Empty)
    (tree : Raw _root_.Alias29.U2752.SignerLog.sub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (words : ∀ k < total, u.reference (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))) =
      u.placed (bank a Q) ((allSched 0).tp k (u.placed (bank a Q)))) :
    let r := posteriorKeepRow a Q input u x owner menu game shell tree rule
    (posteriorSourceWith a Q input u x owner menu).PrefixMask (domain a Q) r.signing.accepted :=
  posterior_prefixMask a Q input u x owner menu words

theorem posteriorKeepRow_digest {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier.Var)
    (game : Game Answer) (shell : Panel _root_.Alias29.U2752.SignerLog.sub.sizes Empty)
    (tree : Raw _root_.Alias29.U2752.SignerLog.sub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message) (on : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let r := posteriorKeepRow a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    r.signing.digest r.menu (u.reference (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w := by
  intro r w
  let f := rowDecisions a Q input u.posteriorOrdinary x.1
  have ok : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f := by
    simpa only [frameLive, decide_eq_true_eq] using on
  have carry : Uniform2752.Reader.ConcreteKernel.InstalledPosterior.carryOfTop
      u.raw u.posteriorOrdinary = pairCarry r.signing.pair :=
    source_pair_carry a Q input u x owner menu
  rw [digest_frame_iff a Q input u r.signing r.menu x.1 k, FrameDigest.eq_true_iff_eq,
    FrameDigest.signing_isSome_iff_pick, reference_frame a Q u k, frameDecoder,
    carry_shift, carry, FrameDigest.decoder_isSome_iff_pick]
  apply (FrameDigest.agree_iff_at_pick _ _).mpr
  intro p _
  rw [FrameDigest.allowed_iff_usable_keep]
  exact ⟨fun yes => ⟨ok,yes⟩, fun yes => yes.2⟩

theorem posteriorKeepRow_read {coin : Draw} (u : Snapshot (domain a Q) coin)
    (i : Fin (decoded a Q input).N)
    (owner : SignedRow.PointOwner) (baseMenu : Menu _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier.Var)
    (game : Game Answer) (shell : Panel _root_.Alias29.U2752.SignerLog.sub.sizes Empty)
    (tree : Raw _root_.Alias29.U2752.SignerLog.sub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (on : frameLive a Q input u.posteriorOrdinary ((decoded a Q input).dec u.raw u.posteriorOrdinary i).1 = true) :
    let x := (decoded a Q input).dec u.raw u.posteriorOrdinary i
    let r := posteriorKeepRow a Q input u x owner baseMenu game shell tree rule
    r.signing.shell.selector (k, r.signing.digest r.menu (u.reference (bank a Q)) k) =
      observedWords a Q u.posteriorOrdinary k := by
  intro x r
  obtain ⟨fib, option, read⟩ := decoded_live_frames a Q input u.raw u.posteriorOrdinary i on
  have same := posteriorKeepRow_digest a Q input u x owner baseMenu game shell tree rule k on
  have select : r.signing.shell.selector = fib := by
    change (match x.2.2.2.2 with | none => shell | some selector => {shell with selector := selector}).selector = fib
    change x.2.2.2.2 = some fib at option
    rw [option] <;> rfl
  rw [select, same]
  exact read k

#print axioms posteriorKeepRow_prefix
#print axioms posteriorKeepRow_digest
#print axioms posteriorKeepRow_read
end
end Uniform2752.Reader.Prep.Measure.Snapshot
