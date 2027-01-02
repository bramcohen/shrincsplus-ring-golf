import ReaderPlacedKeep2752

/-! A separate posterior with the placed top carry. See ReaderKeptPrefix2752.md.
No equality with the original reference posterior is assumed. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot.PlacedPosterior

open ShrincsGolf
open Alias29.U2752 (legacy2752 SignerLog)
open Alias29.U2754.Images (RawTable)
open Alias29.Digest (Answer)
open Uniform2752.Reader.ConcreteKernel
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior
  (frameLive rowDecisions observedWords Payload rowDecisions_splice observedWords_splice frameWords)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Signing SignedRow Supplier ReturnChoice Menu TopReplay)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 23000
set_option exponentiation.threshold 10000

private def singletonCoin : Draw where
  I := Unit
  wt := fun _ => 1
  pos := by simp
  total := by simp

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

private def table (raw : RawTable) (h : Tables (domain a Q)) :
    Snapshot (domain a Q) singletonCoin :=
  ⟨raw,(),fun d => some (h d)⟩

def decoder (raw : RawTable) (h : Tables (domain a Q)) (seed : SeedWords) :=
  let pair := (TopReplay.normalized raw ((table a Q raw h).placed (bank a Q))).getD (0,0)
  decoderP point2752 (quietScan (FrameDigest.pairCarry pair)) (rowDecisions a Q input h seed)

theorem decoder_splice (raw : RawTable) (h : Tables (domain a Q))
    (words : ↥msgCoordinates → BitVec 256) (seed : SeedWords) :
    decoder a Q input raw (spliceMsg h words) seed = decoder a Q input raw h seed := by
  have pair := (normalized_top_pairs_eq_of_message_splice a Q
    (table a Q raw h) (table a Q raw (spliceMsg h words)) seed words rfl rfl).2
  change TopReplay.normalized raw ((table a Q raw (spliceMsg h words)).placed (bank a Q)) =
    TopReplay.normalized raw ((table a Q raw h).placed (bank a Q)) at pair
  simp only [decoder,pair,rowDecisions_splice]

def kernel : RawTable → Tables (domain a Q) → Payload → ℚ :=
  posteriorKernel (fun _ h => frameLive a Q input h) (decoder a Q input)
    (fun _ h => observedWords a Q h)

def decoded : DecodedKernel (kernel a Q input) := by
  unfold kernel
  exact posteriorDecodedKernel _ _ _

theorem flat : Marginal.Flat (kernel a Q input) := by
  unfold kernel
  exact posteriorKernel_flat _ _ _

theorem kernel_frame_sum (raw : RawTable) (h : Tables (domain a Q)) (x : Payload) :
    (∑ w : ↥msgCoordinates → BitVec 256, kernel a Q input raw (spliceMsg h w) x) =
      (Fintype.card (BitVec 256) : ℚ) ^ Fintype.card (Salt × Message) *
        priorProductWt (frameLive a Q input h) (decoder a Q input raw h) x := by
  have weight (w : ↥msgCoordinates → BitVec 256) :
      kernel a Q input raw (spliceMsg h w) x =
        posteriorProductWt (frameLive a Q input h) (decoder a Q input raw h) (frameWords w) x := by
    change posteriorProductWt (frameLive a Q input (spliceMsg h w))
      (decoder a Q input raw (spliceMsg h w)) (observedWords a Q (spliceMsg h w)) x = _
    have hl : frameLive a Q input (spliceMsg h w) = frameLive a Q input h := by
      funext seed
      simp only [frameLive, rowDecisions_splice]
    have hd := funext (decoder_splice a Q input raw h w)
    have words : observedWords a Q (spliceMsg h w) = frameWords w :=
      funext (observedWords_splice a Q h w)
    rw [hl, hd, words]
  simp_rw [weight]
  rw [Equiv.sum_comp frameWords]
  exact posteriorProductWt_frame_sum _ _ x

theorem decoded_positive (raw : RawTable) (h : Tables (domain a Q))
    (i : Fin (decoded a Q input).N) :
    0 < kernel a Q input raw h ((decoded a Q input).dec raw h i) := by
  let dk := decoded a Q input
  let x := dk.dec raw h i
  letI : Nonempty {j : Fin dk.N // dk.dec raw h j = x} := ⟨⟨i, rfl⟩⟩
  have card : (0 : ℚ) < Fintype.card {j : Fin dk.N // dk.dec raw h j = x} := by positivity
  rw [dk.count] at card
  change 0 < kernel a Q input raw h x
  by_contra! nonpos
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg dk.N) nonpos)) card

theorem decoded_live_frames (raw : RawTable) (h : Tables (domain a Q))
    (i : Fin (decoded a Q input).N)
    (on : frameLive a Q input h ((decoded a Q input).dec raw h i).1 = true) :
    let x := (decoded a Q input).dec raw h i
    ∃ fib, x.2.2.2.2 = some fib ∧ ∀ k : Salt × Message,
      fib (k, decoder a Q input raw h x.1 (observedWords a Q h k)) = observedWords a Q h k :=
  posteriorProductWt_live (frameLive a Q input h) (decoder a Q input raw h)
    (observedWords a Q h) _ on (decoded_positive a Q input raw h i)

/-- Every live slot uses the exact placed digest as the selector key. -/
theorem service_readback {coin : Draw} (u : Snapshot (domain a Q) coin)
    (i : Fin (decoded a Q input).N)
    (owner : SignedRow.PointOwner) (menu : Menu Supplier.Var)
    (game : Game Answer) (shell : Panel SignerLog.sub.sizes Empty)
    (tree : Raw SignerLog.sub.sizes Bool) (rule : ReturnChoice.Source.ReceiptRule)
    (on : frameLive a Q input u.posteriorOrdinary
      ((decoded a Q input).dec u.raw u.posteriorOrdinary i).1 = true) :
    let x := (decoded a Q input).dec u.raw u.posteriorOrdinary i
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let r := posteriorPlacedRowWith a Q input u x owner menu game shell tree rule
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    let service : Signing := { r.signing with accepted := fun p => p ∈ FrameDigest.keep f }
    src.PrefixMask (domain a Q) service.accepted ∧
      ∀ k : Salt × Message,
        service.shell.selector (k,service.digest r.menu (u.placed (bank a Q)) k) =
          observedWords a Q u.posteriorOrdinary k := by
  intro x src r f service
  refine ⟨placed_keep_prefixMask a Q input u x owner menu,?_⟩
  obtain ⟨fib,option,read⟩ := decoded_live_frames a Q input u.raw u.posteriorOrdinary i on
  have select : service.shell.selector = fib := by
    change (match x.2.2.2.2 with | none => shell | some selector =>
      {shell with selector := selector}).selector = fib
    change x.2.2.2.2 = some fib at option
    rw [option] <;> rfl
  have usable : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f := by
    simpa only [frameLive,decide_eq_true_eq] using on
  intro k
  have eq : service.digest r.menu (u.placed (bank a Q)) k =
      decoder a Q input u.raw u.posteriorOrdinary x.1 (observedWords a Q u.posteriorOrdinary k) := by
    have actual := keep_service_word r.signing r.menu (u.placed (bank a Q)) f k usable
    rw [placed_frame_word a Q u k] at actual
    exact actual
  rw [select,eq]
  exact read k

#print axioms decoder_splice
#print axioms flat
#print axioms kernel_frame_sum
#print axioms decoded_positive
#print axioms decoded_live_frames
#print axioms service_readback
end
end Uniform2752.Reader.Prep.Measure.Snapshot.PlacedPosterior
