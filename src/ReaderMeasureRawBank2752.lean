import ReaderMeasureSeedFactory2752
import ReaderMeasureMean2752
import Uniform2752CoupledInstall
import Uniform2752NonceTopCoeff

/-! Recover the original raw coefficient ticket from the measured cell. -/
namespace Uniform2752.Reader.Prep.Measure.SeedFactory

open ShrincsGolf
open Alias29.Images.Tree (seed128)
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2754.Images (Address RawTable gather gather_bij install read_installed request select)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key request_gen)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay (seedEq)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (installationSeed installationSeed_ok)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

variable {a : Adversary signSub.sizes} {Q : ℕ}
    {input : Input legacy2752.sizes .sign} {coin : Draw} {V : Type}
    (f : SeedFactory a Q input coin V)

theorem book_raw (n : ℕ) (b : f.direct.pad.book.space.Leaf n) :
    gather (fun p => f.direct.pad.book.table n b (request (installationSeed (secret b.1.2.1)) p)) =
      b.1.1.1.1 := by
  let sk := secret b.1.2.1
  let I := (f.direct.pad.book.atIndex b.1).genuine
  have genuine (p : Address) :
      f.direct.pad.book.table n b (request (installationSeed sk) p) =
        I (request (installationSeed sk) p) :=
    (f.direct.pad.book.installed n b).genuine _ (request_gen sk _ p (installationSeed_ok sk))
  refine (congrArg gather (funext genuine)).trans ?_
  rw [← seedEq sk]
  exact (f.record b.1.1).gather_at (bank a Q) sk
    ((f.service (f.record b.1.1)).ordinary b.1.2.1 (fun d => b.1.2.2 (.inl d)))

theorem cell_raw (n : ℕ) (ω : f.direct.pad.common.Rows n) (i j : Fin (2^128)) :
    gather (fun p => (f.direct.pad.common.atCell n ω i j).T (request (installationSeed (key i j)) p)) =
      (f.direct.pad.book.space.cell n ω (i, j)).1.1.1.1 := by
  rw [← f.direct.pad.common.cell_key n ω i j]
  exact f.book_raw n (f.direct.pad.book.space.cell n ω (i, j))

private theorem coverInstalled (a : Adversary signSub.sizes) (Q : ℕ) (sk : SecretKey)
    (p : Address) : request (installationSeed sk) p ∈ domain a Q := by
  rw [← seedEq sk]
  exact Snapshot.cover (bank a Q) sk p

theorem book_reinstall (n : ℕ) (b : f.direct.pad.book.space.Leaf n) :
    let sk := secret b.1.2.1
    let h : Tables (domain a Q) := fun d => f.direct.pad.book.table n b d.val
    install (installationSeed sk) (domain a Q) (coverInstalled a Q sk) b.1.1.1.1 h = h := by
  intro sk h
  let s := installationSeed sk
  let put := install s (domain a Q) (coverInstalled a Q sk) b.1.1.1.1 h
  let incl := select s (domain a Q) (coverInstalled a Q sk)
  have agree : put ∘ incl = h ∘ incl := gather_bij.1
    ((read_installed s (domain a Q) (coverInstalled a Q sk) _ h).trans (f.book_raw n b).symm)
  funext d
  by_cases hit : ∃ p : Address, request s p = d.val
  · obtain ⟨p, same⟩ := hit
    have hd : incl p = d := Subtype.ext same
    exact hd ▸ congrFun agree p
  · exact Alias29.U2754.Images.untouched s (domain a Q) (coverInstalled a Q sk) _ h d
      (fun p same => hit ⟨p, same⟩)

#print axioms book_raw
#print axioms cell_raw
#print axioms book_reinstall

end
end Uniform2752.Reader.Prep.Measure.SeedFactory
