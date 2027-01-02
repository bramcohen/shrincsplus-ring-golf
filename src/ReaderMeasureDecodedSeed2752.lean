import ReaderMeasureDecodedSalt2752
import ReaderInstalledDecode2752

/-! Place the early decoded seed vector at the genuine bottom locations. -/
namespace Uniform2752.Reader.Prep.Measure.InstalledSeedMarginal

open ShrincsGolf Finset
open Alias29.U2754.Images (Address RawTable install request)
open Uniform2752.Reader.PM (replaceAt at_entry)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (deepQuery deep_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (form seedCell cell_inj encode_eq saltQuery salt_value)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (installationSeed request_low prodMean ignoreMean)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

abbrev SeedLoc := {l : Loc // form l = .seed}

def seedQuery (sk : SecretKey) (l : SeedLoc) : Query := deepQuery (seedCell sk l.val)

variable {D : Finset Query}

def seedSites (sk : SecretKey) (cover : ∀ l : SeedLoc, seedQuery sk l ∈ D) : SeedLoc ↪ ↥D where
  toFun l := ⟨seedQuery sk l, cover l⟩
  inj' := by
    intro l k e
    have packet := congrArg (fun d : ↥D => d.val.2.toNat) e
    have cells : seedCell sk l.val = seedCell sk k.val :=
      cell_inj ((encode_eq (seedCell sk l.val)).trans (packet.trans (encode_eq (seedCell sk k.val)).symm))
    exact Subtype.ext (congrArg Prod.fst cells)

theorem seed_low (sk : SecretKey) (l : SeedLoc) : (seedQuery sk l).2.toNat % 256 = 231 := by
  change (deepQuery (seedCell sk l.val)).2.toNat % 256 = 231
  rw [← encode_eq]
  exact deep_low _

theorem seed_ne_request (sk : SecretKey) (l : SeedLoc) (p : Address) :
    seedQuery sk l ≠ request (installationSeed sk) p := by
  intro eq
  have low := seed_low sk l
  rw [eq, request_low] at low
  omega

theorem seed_ne_salt (sk : SecretKey) (l : SeedLoc) (m : Message) :
    seedQuery sk l ≠ saltQuery sk m := by
  intro eq
  have low := seed_low sk l
  rw [eq, salt_value] at low
  omega

def replaceSeeds (e : SeedLoc ↪ ↥D) (h : Tables D) (s : SeedWords) : Tables D :=
  replaceAt e h (fun l => s l.val)

def swapSeeds (e : SeedLoc ↪ ↥D) : Equiv.Perm (Tables D × SeedWords) :=
  (show Function.Involutive (fun p : Tables D × SeedWords =>
    (replaceSeeds e p.1 p.2, fun l => if h : form l = .seed then p.1 (e ⟨l,h⟩) else p.2 l)) from by
    intro p
    apply Prod.ext
    · funext d
      by_cases hit : ∃ l, e l = d
      · obtain ⟨l, rfl⟩ := hit
        unfold replaceSeeds
        rw [at_entry, dif_pos l.property]
      · simp only [replaceSeeds, replaceAt, dif_neg hit]
    · funext l
      by_cases active : form l = .seed
      · simp [active, replaceSeeds, at_entry]
      · simp [active]).toPerm

theorem installed_seed_mean (sk : SecretKey) (cover : ∀ l : SeedLoc, seedQuery sk l ∈ D)
    (sites : ∀ p, request (installationSeed sk) p ∈ D) (raw : RawTable) (G : Tables D → ℚ) :
    (𝔼 p : Tables D × SeedWords,
      G (replaceSeeds (seedSites sk cover) (install (installationSeed sk) D sites raw p.1) p.2)) =
      𝔼 h : Tables D, G (install (installationSeed sk) D sites raw h) := by
  let e := seedSites sk cover
  have off (p : Address) : ¬ ∃ l, e l = Alias29.U2754.Images.select (installationSeed sk) D sites p :=
    fun ⟨l, eq⟩ => seed_ne_request sk l p (congrArg Subtype.val eq)
  refine (Fintype.expect_equiv (swapSeeds e) _
    (fun p => G (install (installationSeed sk) D sites raw p.1))
    (fun p => congrArg G (InstalledSaltMarginal.replaceAway_install e
      (installationSeed sk) sites off raw p.1 (fun l => p.2 l.val)).symm)).trans ?_
  rw [prodMean]
  simp only [ignoreMean]

#print axioms installed_seed_mean
end
end Uniform2752.Reader.Prep.Measure.InstalledSeedMarginal

namespace Uniform2752.Reader.Prep.Measure.SeedFactory

open ShrincsGolf
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2752.Coupled (fillFree)
open Alias29.U2754.Images (Address request untouched)
open Alias29.Images.Tree (seed128)
open Uniform2752.Reader.PM (replaceAt at_entry)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (seed_gen saltQuery saltWire)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay (seedEq)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2752.Reader.Prep.Measure.InstalledSeedMarginal
  (SeedLoc seedQuery seedSites seed_ne_request seed_ne_salt replaceSeeds)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords SaltWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

variable {a : Adversary signSub.sizes} {Q : ℕ}
    {input : Input legacy2752.sizes .sign} {coin : Draw} {V : Type}
    (f : SeedFactory a Q input coin V)

theorem seed_cover (a : Adversary signSub.sizes) (Q : ℕ) (sk : SecretKey) (l : SeedLoc) :
    seedQuery sk l ∈ domain a Q :=
  bank a Q (_root_.Alias29.U2754.Images.Bank.included rfl)

def withSeeds (words : Snapshot (domain a Q) coin → SeedWords) : SeedFactory a Q input coin V :=
  { f with service := fun u =>
      let r := f.service u
      { r with ordinary := fun j z =>
          replaceSeeds (seedSites (secret j) (seed_cover a Q (secret j))) (r.ordinary j z) (words u) } }

theorem book_seed (words : Snapshot (domain a Q) coin → SeedWords) (n : ℕ)
    (b : (f.withSeeds words).direct.pad.book.space.Leaf n) (l : SeedLoc) :
    (f.withSeeds words).direct.pad.book.table n b (seedQuery (secret b.1.2.1) l) =
      words (f.record b.1.1) l.val := by
  let sk := secret b.1.2.1
  let u := f.record b.1.1
  let z := (f.service u).ordinary b.1.2.1 (fun d => b.1.2.2 (.inl d))
  let e := seedSites sk (seed_cover a Q sk)
  have h := ((f.withSeeds words).direct.pad.book.installed n b).genuine
    (seedQuery sk l) (seed_gen sk l.val l.property)
  change _ = u.installed (bank a Q) sk (replaceSeeds e z (words u)) (seedQuery sk l) at h
  refine h.trans ?_
  unfold Snapshot.installed Proposal.input
  rw [fillFree, dif_pos (seed_cover a Q sk l)]
  have miss (p : Address) : request (seed128 sk) p ≠ seedQuery sk l := by
    rw [seedEq sk]
    exact Ne.symm (seed_ne_request sk l p)
  rw [untouched _ _ _ _ _ _ miss]
  exact at_entry e z (fun k => words u k.val) l

theorem book_salt_withSeeds (cover : ∀ sk m, saltQuery sk m ∈ domain a Q)
    (salt : Snapshot (domain a Q) coin → SaltWords) (seed : Snapshot (domain a Q) coin → SeedWords)
    (n : ℕ) (b : ((f.withSalt cover salt).withSeeds seed).direct.pad.book.space.Leaf n)
    (m : Message) :
    ((f.withSalt cover salt).withSeeds seed).direct.pad.book.table n b (saltQuery (secret b.1.2.1) m) =
      salt (f.record b.1.1) m := by
  let sk := secret b.1.2.1
  let u := f.record b.1.1
  let z := (f.service u).ordinary b.1.2.1 (fun d => b.1.2.2 (.inl d))
  let e := InstalledSaltMarginal.saltSites sk (cover sk)
  let v := seedSites sk (seed_cover a Q sk)
  have read := (((f.withSalt cover salt).withSeeds seed).direct.pad.book.installed n b).genuine
    (saltQuery sk m) (saltWire sk m).2.1
  change _ = u.installed (bank a Q) sk (replaceSeeds v (replaceAt e z (salt u)) (seed u))
    (saltQuery sk m) at read
  refine read.trans ?_
  unfold Snapshot.installed Proposal.input
  rw [fillFree, dif_pos (cover sk m)]
  have miss (p : Address) : request (seed128 sk) p ≠ saltQuery sk m := by
    rw [seedEq sk]
    exact Ne.symm (InstalledSaltMarginal.salt_ne_request sk m p)
  rw [untouched _ _ _ _ _ _ miss]
  have off : ¬ ∃ l, v l = e m :=
    fun ⟨l, eq⟩ => seed_ne_salt sk l m (congrArg Subtype.val eq)
  change replaceSeeds v (replaceAt e z (salt u)) (seed u) (e m) = _
  unfold replaceSeeds
  rw [replaceAt, dif_neg off]
  exact at_entry e z (salt u) m

#print axioms book_salt_withSeeds

end
end Uniform2752.Reader.Prep.Measure.SeedFactory

namespace Uniform2752.Reader.Prep.Measure.PrivateCoinBook

open ShrincsGolf
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Uniform2754.Compiler.Tape.ReaderService (Entry Bid)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (saltQuery)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier renaming Var → SupplierVar
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope (domain)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords SaltWords)
noncomputable section
set_option autoImplicit false

variable (a : Adversary signSub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

def snapshotSeed (u : Snapshot (domain a Q) (coin a Q input)) : SeedWords :=
  (SeedSaltBook.decode a Q input u.raw u.posteriorOrdinary u.privateCoin.2).1

def genuineFactory (rows : Snapshot (domain a Q) (coin a Q input) → Coins → RowInputs)
    (extra : Ticket a → (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry signSub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q))
    (cover : ∀ sk m, saltQuery sk m ∈ domain a Q) :
    SeedFactory a Q input (coin a Q input) SupplierVar :=
  (saltFactory a Q input rows extra target bid complete cover).withSeeds (snapshotSeed a Q input)

#print axioms SeedFactory.book_seed
#print axioms genuineFactory

end
end Uniform2752.Reader.Prep.Measure.PrivateCoinBook
