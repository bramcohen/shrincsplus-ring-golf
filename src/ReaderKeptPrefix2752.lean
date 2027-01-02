import ReaderSnapshotFrameOutcome2752

/-! RL-12.7. Remove the final successful evaluation from the frame test.
See ReaderKeptPrefix2752.md. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf OracleComp
open Alias29.Images.Tree (seed128)
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open _root_.Alias29.U2752.Signer.TopTokens renaming mark → tokenMark

open Uniform2752.Reader.Program (queryList)
open Uniform2752.Reader.PlaceLayers (layerLeaves)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial)


open Alias29.Contest (extend)
open Alias29.Digest (Answer)
open Alias29.U2754.Images (Address request untouched install scatter select)
open Alias29.U2752.PacketClassifier (classifyQuery classify_msg classify_chain)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (chainKind)
open Uniform2752.Digest (pick)
open Uniform2752.Reader.PlaceLayers (allSched total)
open Uniform2752.Digest.Payment (held)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows
  (clearAt mem_keep_decisions_iff ownerCarry scanInput tau q_end stop)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior
  (decoded decoded_live_frames observedWords frameLive frameDecoder Payload rowDecisions
    carry_shift shift observedWords_splice rowDecisions_splice frameDecoder_splice frameWords)
open Uniform2752.Reader.ConcreteKernel (msgCoordinates spliceMsg cleanTab cleanTab_spliceMsg)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Signing SignedRow Menu msg_low)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier renaming Var → SupplierVar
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
variable (a : Adversary signSub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)
open Uniform2752.Digest (Place)
open FrameDigest (picked)

theorem placed_wins_iff_kept_prefix {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar) (p : Place) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    src.Wins (domain a Q) p ↔ p ∈ FrameDigest.keep f ∧ ReachesPaid src (domain a Q) p := by
  intro src f
  constructor
  · intro win
    exact ⟨posteriorPlacedWins_mem_shiftedKeep a Q input u x owner menu p win,
      reachesPaid_of_wins win⟩
  · rintro ⟨kept,reach⟩
    have clear := ((mem_keep_decisions_iff (bank a Q) (paidBase (bank a Q) input)
      (shift a Q x.1 u.posteriorOrdinary) p).mp kept).1
    have fixed := posteriorPlacedSourceWith_fixed a Q input u x owner menu
    refine placed_wins_of_reachesPaid a Q input u x.1 src rfl rfl fixed rfl p clear reach ?_
    intro active z place eligible
    exact posteriorPlacedSourceWith_activeObservation a Q input u x owner menu
      eligible (by simpa only [place] using active)

theorem placed_digest_live_frame_iff_kept_prefix {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let old := posteriorSourceWith a Q input u x owner menu
    let r := posteriorPlacedRowWith a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    tokenMark src.pair = tokenMark old.pair →
    (r.signing.digest r.menu (u.placed (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w ↔
      ∀ p, picked r.signing.pair w p → p ∈ FrameDigest.keep f → ReachesPaid src (domain a Q) p) := by
  intro src old r w f marks
  rw [placed_digest_live_frame_iff_at_pick a Q input u x owner menu game shell tree rule k live marks]
  constructor
  · intro agree p hit kept
    exact reachesPaid_of_wins ((agree p hit).mpr kept)
  · intro reached p hit
    rw [placed_wins_iff_kept_prefix a Q input u x owner menu p]
    exact ⟨And.left, fun kept => ⟨kept, reached p hit kept⟩⟩

theorem placed_before_observed {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar) (p : Place) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    src.Before (domain a Q) p →
      ∃ k, picked src.pair (observedWords a Q u.posteriorOrdinary k) p := by
  rintro src ⟨trial,m,y,reach,i,room,_,_,_,j,lt,hit⟩
  let k : Salt × Message := (sourceSaltAt src m j,m)
  refine ⟨k,?_⟩
  rw [← placed_frame_word a Q u k]
  change sourcePickAt src m j = some p
  exact (fitted_pickAt_eq reach.fit m (lt.trans room)).symm.trans hit

theorem placed_prefix_readback_iff {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let old := posteriorSourceWith a Q input u x owner menu
    let r := posteriorPlacedRowWith a Q input u x owner menu game shell tree rule
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    tokenMark src.pair = tokenMark old.pair →
    ((∃ A, src.PrefixMask (domain a Q) A ∧
      ∀ k : Salt × Message,
        let service : Signing := { r.signing with accepted := A }
        service.digest r.menu (u.placed (bank a Q)) k =
          frameDecoder a Q input u.raw u.posteriorOrdinary x.1
            (observedWords a Q u.posteriorOrdinary k)) ↔
      ∀ p, src.Before (domain a Q) p → p ∉ FrameDigest.keep f) := by
  intro src old r f marks
  constructor
  · rintro ⟨A,mask,read⟩ p earlier kept
    obtain ⟨k,hit⟩ := placed_before_observed a Q input u x owner menu p earlier
    have same := (placed_mask_digest_iff_at_pick a Q input u x owner menu game shell tree
      rule A k live marks).mp (read k)
    exact mask.2 p earlier ((same p hit).mpr kept)
  · intro reject
    refine ⟨fun p => p ∈ FrameDigest.keep f,
      ⟨posteriorPlacedWins_mem_shiftedKeep a Q input u x owner menu,reject⟩,?_⟩
    intro k
    exact (placed_mask_digest_iff_at_pick a Q input u x owner menu game shell tree
      rule (fun p => p ∈ FrameDigest.keep f) k live marks).mpr (fun _ _ => Iff.rfl)

theorem prefixMask_of_no_wins {V : Type} (src : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source V)
    (D : Finset Query) (absent : ∀ p, ¬ src.Wins D p) (A : Place → Prop) :
    src.PrefixMask D A := by
  refine ⟨fun p win => (absent p win).elim,?_⟩
  rintro p ⟨w,m,y,reach,_⟩
  exact (absent (w.place m y) ⟨w,m,y,reach,rfl⟩).elim

#print axioms placed_before_observed
#print axioms placed_prefix_readback_iff
#print axioms prefixMask_of_no_wins
#print axioms placed_wins_iff_kept_prefix
#print axioms placed_digest_live_frame_iff_kept_prefix
end
end Uniform2752.Reader.Prep.Measure.Snapshot
