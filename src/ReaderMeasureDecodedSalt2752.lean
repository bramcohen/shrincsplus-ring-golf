import ReaderMeasureCoins2752
import ReaderInstalledSaltMarginal2752
import Uniform2752NonceTopCoeff

/-! The genuine measured salt word is the actual early decoded word. -/
namespace Uniform2752.Reader.Prep.Measure.SeedFactory

open ShrincsGolf
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2752.Coupled (fillFree)
open Alias29.U2754.Images (untouched)
open Uniform2752.Reader.PM (replaceAt at_entry)
open Uniform2754.Compiler.Tape.ReaderService (Entry Bid)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (saltQuery saltWire)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay (seedEq)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords SaltWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 23000

variable {a : Adversary signSub.sizes} {Q : ℕ}
    {input : Input legacy2752.sizes .sign} {coin : Draw} {V : Type}
    (f : SeedFactory a Q input coin V)

def withSalt
    (cover : ∀ sk m, saltQuery sk m ∈ domain a Q)
    (words : Snapshot (domain a Q) coin → SaltWords) : SeedFactory a Q input coin V :=
  { f with service := fun u =>
      let r := f.service u
      { r with ordinary := fun j z =>
          replaceAt (InstalledSaltMarginal.saltSites (secret j) (cover (secret j)))
            (r.ordinary j z) (words u) } }

theorem book_salt
    (cover : ∀ sk m, saltQuery sk m ∈ domain a Q)
    (words : Snapshot (domain a Q) coin → SaltWords) (n : ℕ)
    (b : (f.withSalt cover words).direct.pad.book.space.Leaf n) (m : Message) :
    (f.withSalt cover words).direct.pad.book.table n b (saltQuery (secret b.1.2.1) m) =
      words (f.record b.1.1) m := by
  let sk := secret b.1.2.1
  let u := f.record b.1.1
  let z := (f.service u).ordinary b.1.2.1 (fun d => b.1.2.2 (.inl d))
  let e := InstalledSaltMarginal.saltSites sk (cover sk)
  have h := ((f.withSalt cover words).direct.pad.book.installed n b).genuine
    (saltQuery sk m) (saltWire sk m).2.1
  change _ = u.installed (bank a Q) sk (replaceAt e z (words u)) (saltQuery sk m) at h
  refine h.trans ?_
  unfold Snapshot.installed Proposal.input
  rw [fillFree, dif_pos (cover sk m)]
  have miss (p : Alias29.U2754.Images.Address) :
      Alias29.U2754.Images.request (Alias29.Images.Tree.seed128 sk) p ≠ saltQuery sk m := by
    rw [seedEq sk]
    exact Ne.symm (InstalledSaltMarginal.salt_ne_request sk m p)
  rw [untouched _ _ _ _ _ _ miss]
  exact at_entry e z (words u) m

end
end Uniform2752.Reader.Prep.Measure.SeedFactory

namespace Uniform2752.Reader.Prep.Measure.PrivateCoinBook

open ShrincsGolf
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Uniform2754.Compiler.Tape.ReaderService (Entry Bid)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (saltQuery)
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

def snapshotSalt (u : Snapshot (domain a Q) (coin a Q input)) : SaltWords :=
  (SeedSaltBook.decode a Q input u.raw u.posteriorOrdinary u.privateCoin.2).2.1

def saltFactory (rows : Snapshot (domain a Q) (coin a Q input) → Coins → RowInputs)
    (extra : Ticket a → (SeedWords × SaltWords) → ↥(domain a Q) → Prop)
    (target : Snapshot (domain a Q) (coin a Q input) → Equiv.Perm (↥(domain a Q)))
    (bid : Snapshot (domain a Q) (coin a Q input) → List (Entry signSub.sizes) → Query → Bid)
    (complete : Snapshot (domain a Q) (coin a Q input) → Column →
      Tables (domain a Q) → Tables (domain a Q))
    (cover : ∀ sk m, saltQuery sk m ∈ domain a Q) :
    SeedFactory a Q input (coin a Q input) SupplierVar :=
  (factory a Q input rows extra target bid complete).withSalt cover (snapshotSalt a Q input)

#print axioms SeedFactory.book_salt
#print axioms saltFactory

end
end Uniform2752.Reader.Prep.Measure.PrivateCoinBook
