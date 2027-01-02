import ReaderInstalledChainMarginal2752
import ReaderInstalledSaltMarginal2752
import ReaderPosteriorFrameSplice2752

/-! Use the actual early decoder to supply the physical column's salt starts. -/
namespace Uniform2752.Reader.Prep.Measure.DecodedSaltStarts

open ShrincsGolf Finset
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2754.Images (RawTable Address install request)
open Uniform2752.Reuse.Mask (runDomain2752)
open Uniform2752.Reader.QuarterShift (phiShiftEquiv)
open Uniform2752.Reader.PM (quarter_book replaceAt)
open Uniform2752.Reader.ConcreteKernel (Marginal)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (decoded flat)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (saltQuery starts)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts writeStart start_write write_back)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (installationSeed prodMean ignoreMean)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords SaltWords)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000

private def vectorSwap : Equiv.Perm (SaltWords × Starts) :=
  (show Function.Involutive (fun p : SaltWords × Starts =>
    ((fun m => writeStart (p.1 m) (p.2 m)), starts p.1)) from by
      intro p
      apply Prod.ext
      · funext m
        exact write_back (p.1 m) (p.2 m)
      · funext m
        exact start_write (p.1 m) (p.2 m)).toPerm

theorem actual_starts_mean (G : Starts → ℚ) :
    (𝔼 w : SaltWords, G (starts w)) = 𝔼 s : Starts, G s := by
  calc
    _ = 𝔼 p : SaltWords × Starts, G (vectorSwap p).2 := by
      rw [prodMean]
      change (𝔼 w : SaltWords, G (starts w)) = 𝔼 w : SaltWords, 𝔼 _ : Starts, G (starts w)
      simp only [ignoreMean]
    _ = 𝔼 p : SaltWords × Starts, G p.2 :=
      Fintype.expect_equiv vectorSwap _ _ (fun _ => rfl)
    _ = _ := by
      rw [prodMean]
      exact ignoreMean _

variable (a : Adversary signSub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

theorem decoded_seed_word_mean (raw : RawTable) (h : Tables (domain a Q))
    (G : SeedWords → SaltWords → ℚ) :
    (𝔼 i : Fin (decoded a Q input).N, let x := (decoded a Q input).dec raw h i
      G x.1 x.2.1) =
      𝔼 seed : SeedWords, 𝔼 w : SaltWords, G seed w := by
  let dk := decoded a Q input
  let e := Marginal.slots dk (flat a Q input) raw h
  letI : Nonempty (Fin (dk.N / (Fintype.card SeedWords * Fintype.card SaltWords))) :=
    ⟨(e ⟨0, dk.hN⟩).2⟩
  refine (Fintype.expect_equiv e _ (fun c => G c.1.1 c.1.2) (fun _ => rfl)).trans ?_
  rw [prodMean]
  simp only [ignoreMean]
  exact prodMean (fun p : SeedWords × SaltWords => G p.1 p.2)

theorem decoded_seed_start_mean (raw : RawTable) (h : Tables (domain a Q))
    (G : SeedWords → Starts → ℚ) :
    (𝔼 i : Fin (decoded a Q input).N, let x := (decoded a Q input).dec raw h i
      G x.1 (starts x.2.1)) =
      𝔼 seed : SeedWords, 𝔼 s : Starts, G seed s := by
  refine (decoded_seed_word_mean a Q input raw h (fun s w => G s (starts w))).trans ?_
  apply congrArg (fun H : SeedWords → ℚ => univ.expect H)
  funext s
  exact actual_starts_mean (G s)

variable (sk : SecretKey) (adv : Adversary Alias29.U2752.images2752.sizes)
    (hd : runDomain2752 adv ⊆ domain a Q) (outside : Query → BitVec 256)
    (sites : ∀ p : Address, request (installationSeed sk) p ∈ domain a Q)
    (saltCover : ∀ m, saltQuery sk m ∈ domain a Q)

def finishColumn (raw : RawTable) (h : Tables (domain a Q))
    (seed : SeedWords) (s : Starts) : Tables (domain a Q) :=
  InstalledSaltMarginal.restore (InstalledSaltMarginal.saltSites sk saltCover)
    (phiShiftEquiv (domain a Q) (quarter_book (bank a Q)) seed
      (InstalledChainMarginal.place (domain a Q) sk adv hd outside
        (install (installationSeed sk) (domain a Q) sites raw h))) s

theorem decoded_column_mean (raw : RawTable) (G : Tables (domain a Q) → ℚ) :
    (𝔼 h : Tables (domain a Q), 𝔼 i : Fin (decoded a Q input).N,
      let x := (decoded a Q input).dec raw h i
      G (finishColumn a Q sk adv hd outside sites saltCover raw h x.1 (starts x.2.1))) =
      𝔼 h : Tables (domain a Q), G (install (installationSeed sk) (domain a Q) sites raw h) := by
  let R := InstalledSaltMarginal.restore (InstalledSaltMarginal.saltSites sk saltCover)
  let test (h : Tables (domain a Q)) := 𝔼 s : Starts, G (R h s)
  calc
    _ = 𝔼 h : Tables (domain a Q), 𝔼 seed : SeedWords,
        𝔼 s : Starts, G (finishColumn a Q sk adv hd outside sites saltCover raw h seed s) := by
      apply congrArg (fun H : Tables (domain a Q) → ℚ => univ.expect H)
      funext h
      exact decoded_seed_start_mean a Q input raw h
        (fun seed s => G (finishColumn a Q sk adv hd outside sites saltCover raw h seed s))
    _ = 𝔼 seed : SeedWords, 𝔼 h : Tables (domain a Q),
        𝔼 s : Starts, G (finishColumn a Q sk adv hd outside sites saltCover raw h seed s) := by
      rw [expect_comm]
    _ = 𝔼 seed : SeedWords, 𝔼 h : Tables (domain a Q),
        test (install (installationSeed sk) (domain a Q) sites raw h) := by
      apply congrArg (fun H : SeedWords → ℚ => univ.expect H)
      funext seed
      exact InstalledChainMarginal.installed_chain_quarter_mean (domain a Q) sk adv hd outside sites
        (quarter_book (bank a Q)) seed raw test
    _ = 𝔼 h : Tables (domain a Q), test (install (installationSeed sk) (domain a Q) sites raw h) :=
      ignoreMean _
    _ = _ := by
      change (𝔼 h : Tables (domain a Q), 𝔼 s : Starts,
        G (R (install (installationSeed sk) (domain a Q) sites raw h) s)) = _
      rw [← prodMean (fun p : Tables (domain a Q) × Starts =>
        G (R (install (installationSeed sk) (domain a Q) sites raw p.1) p.2))]
      exact InstalledSaltMarginal.installed_salt_mean sk saltCover sites raw G

def finishFullColumn (raw : RawTable) (h : Tables (domain a Q))
    (seed : SeedWords) (w : SaltWords) : Tables (domain a Q) :=
  replaceAt (InstalledSaltMarginal.saltSites sk saltCover)
    (phiShiftEquiv (domain a Q) (quarter_book (bank a Q)) seed
      (InstalledChainMarginal.place (domain a Q) sk adv hd outside
        (install (installationSeed sk) (domain a Q) sites raw h))) w

theorem decoded_full_column_mean (raw : RawTable) (G : Tables (domain a Q) → ℚ) :
    (𝔼 h : Tables (domain a Q), 𝔼 i : Fin (decoded a Q input).N,
      let x := (decoded a Q input).dec raw h i
      G (finishFullColumn a Q sk adv hd outside sites saltCover raw h x.1 x.2.1)) =
      𝔼 h : Tables (domain a Q), G (install (installationSeed sk) (domain a Q) sites raw h) := by
  let R := replaceAt (A := BitVec 256) (InstalledSaltMarginal.saltSites sk saltCover)
  let test (h : Tables (domain a Q)) := 𝔼 w : SaltWords, G (R h w)
  calc
    _ = 𝔼 h : Tables (domain a Q), 𝔼 seed : SeedWords,
        𝔼 w : SaltWords, G (finishFullColumn a Q sk adv hd outside sites saltCover raw h seed w) := by
      apply congrArg (fun H : Tables (domain a Q) → ℚ => univ.expect H)
      funext h
      exact decoded_seed_word_mean a Q input raw h
        (fun seed w => G (finishFullColumn a Q sk adv hd outside sites saltCover raw h seed w))
    _ = 𝔼 seed : SeedWords, 𝔼 h : Tables (domain a Q),
        𝔼 w : SaltWords, G (finishFullColumn a Q sk adv hd outside sites saltCover raw h seed w) := by
      rw [expect_comm]
    _ = 𝔼 seed : SeedWords, 𝔼 h : Tables (domain a Q),
        test (install (installationSeed sk) (domain a Q) sites raw h) := by
      apply congrArg (fun H : SeedWords → ℚ => univ.expect H)
      funext seed
      exact InstalledChainMarginal.installed_chain_quarter_mean (domain a Q) sk adv hd outside sites
        (quarter_book (bank a Q)) seed raw test
    _ = 𝔼 h : Tables (domain a Q), test (install (installationSeed sk) (domain a Q) sites raw h) :=
      ignoreMean _
    _ = _ := by
      change (𝔼 h : Tables (domain a Q), 𝔼 w : SaltWords,
        G (R (install (installationSeed sk) (domain a Q) sites raw h) w)) = _
      rw [← prodMean (fun p : Tables (domain a Q) × SaltWords =>
        G (R (install (installationSeed sk) (domain a Q) sites raw p.1) p.2))]
      exact InstalledSaltMarginal.installed_words_mean sk saltCover sites raw G

#print axioms decoded_full_column_mean
#print axioms actual_starts_mean
#print axioms decoded_seed_start_mean
#print axioms decoded_column_mean

end
end Uniform2752.Reader.Prep.Measure.DecodedSaltStarts
