import ReaderPlacedPosterior2752

/-! Install the placed decoder and the kept row. See ReaderKeptPrefix2752.md. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot.PlacedPosterior

open ShrincsGolf
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2754.Images (RawTable)
open Alias29.Digest (Answer)
open Uniform2752.Reader.ConcreteKernel
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior
  (frameLive rowDecisions observedWords Payload rowDecisions_splice observedWords_splice frameWords)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Bid Entry Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Signing SignedRow Menu)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier renaming Var → SupplierVar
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
  (SeedWords SaltWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000
set_option exponentiation.threshold 10000

variable (a : Adversary signSub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

def zeroRank : Rank a Q input :=
  (Marginal.slots (decoded a Q input) (flat a Q input) 0 (fun _ => 0)
    ⟨0, (decoded a Q input).hN⟩).2

abbrev SourceIndex := (base (domain a Q) (coin a Q input)).I

section Realign

variable (f : SeedFactory a Q input (coin a Q input) SupplierVar)
    (seed : ∀ c, f.seed c = c.1.1)

private def fibrePerm (raw : RawTable × Unit) (c : SeedWords × SaltWords)
    (x : Tables (domain a Q)) : Equiv.Perm (Rank a Q input) :=
  rankTransport a Q input f ⟨raw, (c, zeroRank a Q input), x⟩ (seed _)

def realign : Equiv.Perm (SourceIndex a Q input) where
  toFun i := ⟨i.1, (i.2.1.1, fibrePerm a Q input f seed i.1 i.2.1.1 i.2.2 i.2.1.2), i.2.2⟩
  invFun i := ⟨i.1, (i.2.1.1, (fibrePerm a Q input f seed i.1 i.2.1.1 i.2.2).symm i.2.1.2), i.2.2⟩
  left_inv := by rintro ⟨raw, ⟨label, rank⟩, x⟩; simp
  right_inv := by rintro ⟨raw, ⟨label, rank⟩, x⟩; simp

theorem realign_weight (i : SourceIndex a Q input) :
    (base (domain a Q) (coin a Q input)).wt (realign a Q input f seed i) =
      (base (domain a Q) (coin a Q input)).wt i := rfl

theorem realign_decode
    (independent : ∀ (i : SourceIndex a Q input) (r : Rank a Q input),
      (f.record ⟨i.1, (i.2.1.1, r), i.2.2⟩).posteriorOrdinary =
        (f.record i).posteriorOrdinary)
    (i : SourceIndex a Q input) :
    let j := realign a Q input f seed i
    decode a Q input j.1.1 (f.record j).posteriorOrdinary j.2.1 =
      decode a Q input i.1.1 i.2.2 i.2.1 := by
  change decode a Q input i.1.1
    (f.record ⟨i.1, (i.2.1.1, _), i.2.2⟩).posteriorOrdinary
    (i.2.1.1, fibrePerm a Q input f seed i.1 i.2.1.1 i.2.2 i.2.1.2) = _
  rw [independent i _, ← independent i (zeroRank a Q input)]
  exact rankTransport_decode a Q input f
    ⟨i.1, (i.2.1.1, zeroRank a Q input), i.2.2⟩ (seed _) i.2.1.2

end Realign

variable (owner : SignedRow.PointOwner) (baseMenu : Menu SupplierVar)
    (game : Game _root_.Alias29.Digest.Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)

def row (u : Snapshot (domain a Q) (coin a Q input)) : SignedRow SupplierVar :=
  let payload := decode a Q input u.raw u.posteriorOrdinary u.privateCoin
  let r := posteriorPlacedRowWith a Q input u payload owner baseMenu game shell tree rule
  let f := rowDecisions a Q input u.posteriorOrdinary payload.1
  {r with signing := {r.signing with accepted := fun p => p ∈ FrameDigest.keep f }}

def factory (extra : (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry signSub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q)) :
    SeedFactory a Q input (coin a Q input) SupplierVar where
  seed c := c.1.1
  extra c := extra c.1
  service u :=
    ServiceRecord.fromInstalledRow
      (row a Q input owner baseMenu game shell tree rule u) (u.placed (bank a Q))
      ((u.moved (bank a Q)).symm.trans (target u)) (bid u) (complete u)

theorem factory_ordinary_congr
    (extra : (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry signSub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q))
    (i : (base (domain a Q) (coin a Q input)).I) (r : Rank a Q input) :
    let f := factory a Q input owner baseMenu game shell tree rule extra target bid complete
    (f.record ⟨i.1, (i.2.1.1, r), i.2.2⟩).posteriorOrdinary =
      (f.record i).posteriorOrdinary := rfl

theorem factory_address
    (extra : (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry signSub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q))
    (u : Snapshot (domain a Q) (coin a Q input)) :
    (u.moved (bank a Q)).trans
      ((factory a Q input owner baseMenu game shell tree rule extra target bid complete).service u).rebase =
        target u := by
  change (u.moved (bank a Q)).trans ((u.moved (bank a Q)).symm.trans (target u)) = target u
  apply Equiv.ext
  intro d
  simp

variable (extra : (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry signSub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q))

theorem factory_decode (i : SourceIndex a Q input) :
    let f := factory a Q input owner baseMenu game shell tree rule extra target bid complete
    let j := realign a Q input f (fun _ => rfl) i
    decode a Q input j.1.1 (f.record j).posteriorOrdinary j.2.1 =
      decode a Q input i.1.1 i.2.2 i.2.1 := by
  intro f
  exact realign_decode a Q input f (fun _ => rfl)
    (factory_ordinary_congr a Q input owner baseMenu game shell tree rule
      extra target bid complete) i

theorem factory_readback (u : Snapshot (domain a Q) (coin a Q input))
    (on : frameLive a Q input u.posteriorOrdinary u.privateCoin.1.1 = true) :
    let x := decode a Q input u.raw u.posteriorOrdinary u.privateCoin
    let src := posteriorPlacedSourceWith a Q input u x owner baseMenu
    let r := row a Q input owner baseMenu game shell tree rule u
    let f := factory a Q input owner baseMenu game shell tree rule extra target bid complete
    src.PrefixMask (domain a Q) r.signing.accepted ∧
      ∀ k : Salt × Message, r.signing.shell.selector (k,(f.service u).options k) =
        observedWords a Q u.posteriorOrdinary k := by
  have label := decode_label a Q input u.raw u.posteriorOrdinary u.privateCoin
  have eq : (decode a Q input u.raw u.posteriorOrdinary u.privateCoin).1 =
      u.privateCoin.1.1 := congrArg Prod.fst label
  rw [← eq] at on
  exact service_readback a Q input u
    ((Marginal.rank (decoded a Q input) (flat a Q input)
      u.raw u.posteriorOrdinary u.privateCoin.1).symm u.privateCoin.2).val
    owner baseMenu game shell tree rule on

open Alias29.Shortage (Ans)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (seedFoot seedFoot_observations)

theorem inactive_no_selector (u : Snapshot (domain a Q) (coin a Q input))
    (off : frameLive a Q input u.posteriorOrdinary u.privateCoin.1.1 = false) :
    (decode a Q input u.raw u.posteriorOrdinary u.privateCoin).2.2.2.2 = none := by
  have eq : (decode a Q input u.raw u.posteriorOrdinary u.privateCoin).1 =
      u.privateCoin.1.1 := congrArg Prod.fst
    (decode_label a Q input u.raw u.posteriorOrdinary u.privateCoin)
  rw [← eq] at off
  let j := ((Marginal.rank (decoded a Q input) (flat a Q input)
      u.raw u.posteriorOrdinary u.privateCoin.1).symm u.privateCoin.2).val
  exact posteriorProductWt_inactive (frameLive a Q input u.posteriorOrdinary)
    (decoder a Q input u.raw u.posteriorOrdinary) (observedWords a Q u.posteriorOrdinary)
    ((decoded a Q input).dec u.raw u.posteriorOrdinary j) off
    (decoded_positive a Q input u.raw u.posteriorOrdinary j)

/-- Every physical write preserves the sampled decisions and the observed words. -/
theorem written_snapshot (f : SeedFactory a Q input (coin a Q input) SupplierVar)
    (i : f.direct.pad.Index) (v : Query → Ans) :
    frameLive a Q input (f.writtenOrdinary i v) (f.seed i.1.2.1) =
      frameLive a Q input (f.record i.1).posteriorOrdinary (f.seed i.1.2.1) ∧
    observedWords a Q (f.writtenOrdinary i v) =
      observedWords a Q (f.record i.1).posteriorOrdinary := by
  have same : ∀ d, seedFoot a Q input i.1.1.1 (f.seed i.1.2.1) (f.extra i.1.2.1) i.1.2.2 d →
      i.1.2.2 d = (f.record i.1).posteriorOrdinary d :=
    fun d keep => (f.ordinary_agrees i.1 d (.inr (.inl keep))).symm
  obtain ⟨rows,_,words⟩ := seedFoot_observations a Q input i.1.1.1
    (f.seed i.1.2.1) (f.extra i.1.2.1) same
  obtain ⟨writeRows,_,writeWords⟩ := f.written_observations i v
  refine ⟨?_,writeWords.trans words⟩
  unfold frameLive
  simp only [writeRows,rows]

theorem written_cases :
    let f := factory a Q input owner baseMenu game shell tree rule extra target bid complete
    ∀ (i : f.direct.pad.Index) (v : Query → Ans),
      let u := f.record i.1
      let h := f.writtenOrdinary i v
      let x := decode a Q input u.raw u.posteriorOrdinary u.privateCoin
      let src := posteriorPlacedSourceWith a Q input u x owner baseMenu
      let r := row a Q input owner baseMenu game shell tree rule u
      (frameLive a Q input h u.privateCoin.1.1 = false ∧ x.2.2.2.2 = none) ∨
      (frameLive a Q input h u.privateCoin.1.1 = true ∧
        src.PrefixMask (domain a Q) r.signing.accepted ∧
        ∀ k : Salt × Message, (f.service u).sites.selector (k,(f.service u).options k) =
          observedWords a Q h k) := by
  intro f i v u h x src r
  obtain ⟨liveEq,wordsEq⟩ := written_snapshot a Q input f i v
  change frameLive a Q input h u.privateCoin.1.1 =
    frameLive a Q input u.posteriorOrdinary u.privateCoin.1.1 at liveEq
  change observedWords a Q h = observedWords a Q u.posteriorOrdinary at wordsEq
  rw [liveEq,wordsEq]
  cases live : frameLive a Q input u.posteriorOrdinary u.privateCoin.1.1 with
  | false => exact .inl ⟨rfl,inactive_no_selector a Q input u live⟩
  | true =>
    exact .inr ⟨rfl,factory_readback a Q input owner baseMenu game shell tree rule
      extra target bid complete u live⟩

#print axioms inactive_no_selector
#print axioms written_snapshot
#print axioms written_cases
#print axioms realign_weight
#print axioms factory_decode
#print axioms factory_address
#print axioms factory_readback
end
end Uniform2752.Reader.Prep.Measure.Snapshot.PlacedPosterior
