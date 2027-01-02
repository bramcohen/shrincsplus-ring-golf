import ReaderMeasureSeedFactory2752

/-! The actual installed signing ticket carried through posterior realignment. -/
namespace Uniform2752.Reader.Prep.Measure.PrivateCoinBook

open ShrincsGolf Finset
open Alias29.U2752 (legacy2752)
open Alias29.U2754.Images (RawTable install request unpackCoefficients)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Bid Entry Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2752.Reader.ConcreteKernel
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (decoded flat Payload)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables coinSample)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (Pool Tickets rawMass raw_nn raw_one tickets_mean tickets_pos prodMean source privateTape)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords SaltWords)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

abbrev Ticket := Tickets (coinSample a).law.wt

instance ticketNonempty : Nonempty (Ticket a) :=
  tickets_pos _ (coinSample a).law.pos (coinSample a).law.unit

abbrev Index := Ticket a × SeedSaltBook.Index a Q input

def indexNonempty : Nonempty (Index a Q input) :=
  ⟨(Classical.choice (ticketNonempty a), ((0, 0), SeedSaltBook.zeroRank a Q input))⟩

def coin : Draw :=
  letI := indexNonempty a Q input
  Draw.uniform (Index a Q input)

abbrev Source := (base (domain a Q) (coin a Q input)).I

def atRank (i : Source a Q input) (r : SeedSaltBook.Rank a Q input) : Source a Q input :=
  ⟨i.1, (i.2.1.1, (i.2.1.2.1, r)), i.2.2⟩

section Realignment

variable (f : SeedFactory a Q input (coin a Q input) Supplier.Var)
    (seed : ∀ c, f.seed c = c.2.1.1)

private def fibre (i : Source a Q input) : Equiv.Perm (SeedSaltBook.Rank a Q input) :=
  let j := atRank a Q input i (SeedSaltBook.zeroRank a Q input)
  Marginal.seedSaltRankTransport (decoded a Q input) (flat a Q input) j.1.1 j.2.2
    (f.record j).posteriorOrdinary j.2.1.2.1
    (fun k => (f.ordinary_kernel j _ ((congrArg Prod.fst k.property).trans (seed j.2.1).symm)).symm)

def realign : Equiv.Perm (Source a Q input) where
  toFun i := atRank a Q input i (fibre a Q input f seed i i.2.1.2.2)
  invFun i := atRank a Q input i ((fibre a Q input f seed i).symm i.2.1.2.2)
  left_inv := by
    rintro ⟨raw, ⟨ticket, label, rank⟩, h⟩
    change atRank a Q input ⟨raw, (ticket, label, rank), h⟩
      ((fibre a Q input f seed ⟨raw, (ticket, label, rank), h⟩).symm
        (fibre a Q input f seed ⟨raw, (ticket, label, rank), h⟩ rank)) = _
    simp [atRank]
  right_inv := by
    rintro ⟨raw, ⟨ticket, label, rank⟩, h⟩
    change atRank a Q input ⟨raw, (ticket, label, rank), h⟩
      (fibre a Q input f seed ⟨raw, (ticket, label, rank), h⟩
        ((fibre a Q input f seed ⟨raw, (ticket, label, rank), h⟩).symm rank)) = _
    simp [atRank]

theorem realign_weight (i : Source a Q input) :
    (base _ (coin a Q input)).wt (realign a Q input f seed i) =
      (base _ (coin a Q input)).wt i := rfl

theorem realign_decode
    (independent : ∀ i r, (f.record (atRank a Q input i r)).posteriorOrdinary =
      (f.record i).posteriorOrdinary)
    (i : Source a Q input) :
    let j := realign a Q input f seed i
    SeedSaltBook.decode a Q input j.1.1 (f.record j).posteriorOrdinary j.2.1.2 =
      SeedSaltBook.decode a Q input i.1.1 i.2.2 i.2.1.2 := by
  let origin := atRank a Q input i (SeedSaltBook.zeroRank a Q input)
  change SeedSaltBook.decode a Q input i.1.1
    (f.record (atRank a Q input i _)).posteriorOrdinary
    (i.2.1.2.1, fibre a Q input f seed i i.2.1.2.2) = _
  rw [independent i _, ← independent i (SeedSaltBook.zeroRank a Q input)]
  exact Marginal.seedSaltRankTransport_dec (decoded a Q input) (flat a Q input)
    origin.1.1 origin.2.2 (f.record origin).posteriorOrdinary origin.2.1.2.1
    (fun j => (f.ordinary_kernel origin _
      ((congrArg Prod.fst j.property).trans (seed origin.2.1).symm)).symm) i.2.1.2.2

end Realignment

structure RowInputs where
  owner : SignedRow.PointOwner
  menu : Menu Supplier.Var
  game : Game _root_.Alias29.Digest.Answer
  shell : Panel _root_.Alias29.U2752.SignerLog.sub.sizes Empty
  tree : Raw _root_.Alias29.U2752.SignerLog.sub.sizes Bool
  rule : ReturnChoice.Source.ReceiptRule

def row (rows : Snapshot (domain a Q) (coin a Q input) → Coins → RowInputs) (u : Snapshot (domain a Q) (coin a Q input)) :
    SignedRow Supplier.Var :=
  let args := rows u ((coinSample a).out u.privateCoin.1.1)
  let payload := SeedSaltBook.decode a Q input u.raw u.posteriorOrdinary u.privateCoin.2
  Snapshot.posteriorRowWith a Q input u payload args.owner args.menu args.game args.shell args.tree args.rule

def factory (rows : Snapshot (domain a Q) (coin a Q input) → Coins → RowInputs)
    (extra : Ticket a → (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry _root_.Alias29.U2752.SignerLog.sub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q)) :
    SeedFactory a Q input (coin a Q input) Supplier.Var where
  seed c := c.2.1.1
  extra c := extra c.1 c.2.1
  service u := ServiceRecord.fromInstalledRow
    (row a Q input rows u) (u.reference (bank a Q))
    ((u.moved (bank a Q)).symm.trans (target u)) (bid u) (complete u)

theorem factory_ordinary_congr (rows : Snapshot (domain a Q) (coin a Q input) → Coins → RowInputs)
    (extra : Ticket a → (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry _root_.Alias29.U2752.SignerLog.sub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q))
    (i : Source a Q input) (r : SeedSaltBook.Rank a Q input) :
    let f := factory a Q input rows extra target bid complete
    (f.record (atRank a Q input i r)).posteriorOrdinary = (f.record i).posteriorOrdinary := rfl

def originalMean (G : RawTable → Tables (domain a Q) → Ticket a → Payload → ℚ) : ℚ :=
  ∑ raw : RawTable, rawMass unpackCoefficients raw * (𝔼 h : Tables (domain a Q),
    𝔼 c : Ticket a, 𝔼 j : Fin (decoded a Q input).N,
      G raw h c ((decoded a Q input).dec raw h j))

theorem installed_pool_mean (G : RawTable → Tables (domain a Q) → Ticket a → Payload → ℚ) :
    (𝔼 t : Pool a (domain a Q) (Fin (decoded a Q input).N),
      G t.1.1 t.2.1 t.2.2.1 ((decoded a Q input).dec t.1.1 t.2.1 t.2.2.2)) =
        originalMean a Q input G := by
  haveI : Nonempty RawTable := ⟨0⟩
  unfold originalMean
  rw [prodMean, tickets_mean _ (raw_nn unpackCoefficients) (raw_one unpackCoefficients)]
  refine sum_congr rfl fun raw _ => ?_
  congr 1
  rw [prodMean]
  apply congrArg (fun H : Tables (domain a Q) → ℚ => univ.expect H)
  funext h
  exact prodMean _

private theorem early_slot_mean (G : RawTable → Tables (domain a Q) → Ticket a → Payload → ℚ) :
    (∑ i : Source a Q input, (base _ (coin a Q input)).wt i *
      G i.1.1 i.2.2 i.2.1.1 (SeedSaltBook.decode a Q input i.1.1 i.2.2 i.2.1.2)) =
        originalMean a Q input G := by
  letI := indexNonempty a Q input
  refine (SeedSaltBook.uniform_base_mean
    (fun raw h c => G raw h c.1 (SeedSaltBook.decode a Q input raw h c.2))).trans ?_
  unfold originalMean
  refine sum_congr rfl fun raw _ => ?_
  congr 1
  apply congrArg (fun H : Tables (domain a Q) → ℚ => univ.expect H)
  funext h
  let e := Equiv.prodCongr (Equiv.refl (Ticket a))
    (Marginal.slots (decoded a Q input) (flat a Q input) raw h).symm
  exact (Fintype.expect_equiv e
    (fun c => G raw h c.1 ((decoded a Q input).dec raw h c.2))
    (fun c => G raw h c.1 (SeedSaltBook.decode a Q input raw h c.2))
    (fun _ => rfl)).symm.trans (prodMean _)

theorem measured_source_mean (f : SeedFactory a Q input (coin a Q input) Supplier.Var)
    (seed : ∀ c, f.seed c = c.2.1.1)
    (independent : ∀ i r, (f.record (atRank a Q input i r)).posteriorOrdinary =
      (f.record i).posteriorOrdinary)
    (G : RawTable → Tables (domain a Q) → Ticket a → Payload → ℚ) :
    (∑ i : Source a Q input, (base _ (coin a Q input)).wt i *
      G i.1.1 i.2.2 i.2.1.1
        (SeedSaltBook.decode a Q input i.1.1 (f.record i).posteriorOrdinary i.2.1.2)) =
          originalMean a Q input G := by
  rw [← early_slot_mean a Q input G, ← Equiv.sum_comp (realign a Q input f seed)]
  refine sum_congr rfl fun i _ => ?_
  rw [realign_weight]
  exact congrArg (fun p => (base _ (coin a Q input)).wt i * G i.1.1 i.2.2 i.2.1.1 p)
    (realign_decode a Q input f seed independent i)

/-- The source law for the actual installed column and private signing coins. -/
theorem installed_source_mean (σ : SecretKey → BitVec 128)
    (sites : ∀ sk b, request (σ sk) b ∈ domain a Q)
    (sk : SecretKey) (G : Tables (domain a Q) → Coins → ℚ) :
    (∑ i : Source a Q input, (base _ (coin a Q input)).wt i *
      G (install (σ sk) (domain a Q) (sites sk) i.1.1 i.2.2)
        ((coinSample a).out i.2.1.1.1)) =
      𝔼 t : Pool a (domain a Q) (Fin (decoded a Q input).N),
        G (source a (domain a Q) _ σ sites sk t) (privateTape a (domain a Q) _ t) := by
  let test (r : RawTable) (h : Tables (domain a Q)) (c : Ticket a) (_ : Payload) :=
    G (install (σ sk) (domain a Q) (sites sk) r h) ((coinSample a).out c.1)
  exact (early_slot_mean a Q input test).trans (installed_pool_mean a Q input test).symm

#print axioms installed_source_mean
#print axioms realign_decode
#print axioms factory_ordinary_congr
#print axioms installed_pool_mean
#print axioms measured_source_mean

end
end Uniform2752.Reader.Prep.Measure.PrivateCoinBook
