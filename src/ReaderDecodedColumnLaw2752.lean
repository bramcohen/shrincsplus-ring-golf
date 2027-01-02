import ReaderDecodedSaltStarts2752
import ReaderMeasureDecodedSeed2752

/-! Source law of the canonical installed column using one decoded payload. -/
namespace Uniform2752.Reader.Prep.Measure.DecodedColumnLaw

open ShrincsGolf Finset
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2752.PacketClassifier (classify_msg)
open Alias29.U2754.Images (RawTable Address install request untouched)
open Uniform2752.Reuse.Mask (runDomain2752)
open Uniform2752.Reader.PlaceLayers (allSched allSched_cls cls)
open Uniform2752.Reader.Schedule (Sched)
open Uniform2752.Reader.QuarterShift (phiShiftEquiv phiShift_off_quarter)
open Uniform2752.Reader.PM (quarter_book replaceAt)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior
  (decoded observedWords frameLive frameDecoder decoded_live_frames decoded_inactive_frame)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (finiteSchedule)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (saltQuery salt_value msg_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (installationSeed request_low prodMean ignoreMean)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords SaltWords)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable (a : Adversary signSub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)
    (sk : SecretKey) (adv : Adversary Alias29.U2752.images2752.sizes)
    (hd : runDomain2752 adv ⊆ domain a Q) (outside : Query → BitVec 256)
    (sites : ∀ p : Address, request (installationSeed sk) p ∈ domain a Q)
    (saltCover : ∀ m, saltQuery sk m ∈ domain a Q)

private abbrev seedReplace : Tables (domain a Q) → SeedWords → Tables (domain a Q) :=
  InstalledSeedMarginal.replaceSeeds
    (InstalledSeedMarginal.seedSites sk (SeedFactory.seed_cover a Q sk))

private abbrev saltReplace : Tables (domain a Q) → SaltWords → Tables (domain a Q) :=
  replaceAt (InstalledSaltMarginal.saltSites sk saltCover)

def prepared (raw : RawTable) (h : Tables (domain a Q)) (seed : SeedWords) (salt : SaltWords) :
    Tables (domain a Q) :=
  saltReplace a Q sk saltCover (seedReplace a Q sk
    (phiShiftEquiv (domain a Q) (quarter_book (bank a Q)) seed
      (InstalledChainMarginal.place (domain a Q) sk adv hd outside
        (install (installationSeed sk) (domain a Q) sites raw h))) seed) salt

theorem canonical_mean (raw : RawTable) (G : Tables (domain a Q) → ℚ) :
    (𝔼 h : Tables (domain a Q), 𝔼 i : Fin (decoded a Q input).N,
      let x := (decoded a Q input).dec raw h i
      G (prepared a Q sk adv hd outside sites saltCover raw h x.1 x.2.1)) =
      𝔼 h : Tables (domain a Q), G (install (installationSeed sk) (domain a Q) sites raw h) := by
  let A (y : Tables (domain a Q)) := 𝔼 w : SaltWords, G (saltReplace a Q sk saltCover y w)
  let test (s : SeedWords) (y : Tables (domain a Q)) := A (seedReplace a Q sk y s)
  let ordinary := install (installationSeed sk) (domain a Q) sites raw
  calc
    _ = 𝔼 h : Tables (domain a Q), 𝔼 s : SeedWords,
        test s (phiShiftEquiv (domain a Q) (quarter_book (bank a Q)) s
          (InstalledChainMarginal.place (domain a Q) sk adv hd outside (ordinary h))) := by
      apply congrArg (fun K : Tables (domain a Q) → ℚ => univ.expect K)
      funext h
      exact DecodedSaltStarts.decoded_seed_word_mean a Q input raw h
        (fun s w => G (prepared a Q sk adv hd outside sites saltCover raw h s w))
    _ = 𝔼 s : SeedWords, 𝔼 h : Tables (domain a Q),
        test s (phiShiftEquiv (domain a Q) (quarter_book (bank a Q)) s
          (InstalledChainMarginal.place (domain a Q) sk adv hd outside (ordinary h))) := by
      rw [expect_comm]
    _ = 𝔼 s : SeedWords, 𝔼 h : Tables (domain a Q), test s (ordinary h) := by
      apply congrArg (fun K : SeedWords → ℚ => univ.expect K)
      funext s
      exact InstalledChainMarginal.installed_chain_quarter_mean (domain a Q) sk adv hd outside sites
        (quarter_book (bank a Q)) s raw (test s)
    _ = 𝔼 h : Tables (domain a Q), 𝔼 s : SeedWords, A (seedReplace a Q sk (ordinary h) s) := by
      unfold test
      rw [expect_comm]
    _ = 𝔼 h : Tables (domain a Q), A (ordinary h) := by
      rw [← prodMean (fun p : Tables (domain a Q) × SeedWords =>
        A (seedReplace a Q sk (ordinary p.1) p.2))]
      exact InstalledSeedMarginal.installed_seed_mean sk (SeedFactory.seed_cover a Q sk) sites raw A
    _ = _ := by
      change (𝔼 h : Tables (domain a Q), 𝔼 w : SaltWords,
        G (saltReplace a Q sk saltCover (ordinary h) w)) = _
      rw [← prodMean (fun p : Tables (domain a Q) × SaltWords =>
        G (saltReplace a Q sk saltCover (ordinary p.1) p.2))]
      exact InstalledSaltMarginal.installed_words_mean sk saltCover sites raw G

theorem prepared_frame (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (w : SaltWords) (k : Salt × Message) :
    observedWords a Q (prepared a Q sk adv hd outside sites saltCover raw h s w) k =
      observedWords a Q h k := by
  let d : ↥(domain a Q) := ⟨msg k.1 k.2, messages a Q k.1 k.2⟩
  have tag : d.val.2.toNat % 256 = 3 := msg_low k.2 k.1
  have offSalt : ¬ ∃ m, InstalledSaltMarginal.saltSites sk saltCover m = d := by
    rintro ⟨m, eq⟩
    have q : saltQuery sk m = d.val := congrArg Subtype.val eq
    rw [← q, salt_value] at tag
    omega
  have offSeed : ¬ ∃ l,
      InstalledSeedMarginal.seedSites sk (SeedFactory.seed_cover a Q sk) l = d := by
    rintro ⟨l, eq⟩
    have q : InstalledSeedMarginal.seedQuery sk l = d.val := congrArg Subtype.val eq
    rw [← q, InstalledSeedMarginal.seed_low] at tag
    omega
  have offQuarter : ¬ ∃ r,
      Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.isQuarter r ∧ ringQuery r = d.val := by
    rintro ⟨r, _, eq⟩
    rw [← eq] at tag
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at tag
    omega
  have offRaw (p : Address) : request (installationSeed sk) p ≠ d.val := by
    intro same
    rw [← same, request_low] at tag
    omega
  let x := install (installationSeed sk) (domain a Q) sites raw h
  let v := InstalledChainMarginal.place (domain a Q) sk adv hd outside x
  change prepared a Q sk adv hd outside sites saltCover raw h s w d = h d
  unfold prepared saltReplace seedReplace InstalledSeedMarginal.replaceSeeds replaceAt
  rw [dif_neg offSalt, dif_neg offSeed]
  change phiShiftEquiv (domain a Q) (quarter_book (bank a Q)) s v d = h d
  refine (phiShift_off_quarter _ _ _ _ _ offQuarter).trans ?_
  calc
    _ = x d := by
      apply (finiteSchedule sk adv (domain a Q) hd outside).unchanged
      change (allSched sk).cls d.val = none
      rw [allSched_cls]
      change cls (msg k.1 k.2) = none
      unfold cls
      rw [classify_msg]
      rfl
    _ = _ := untouched _ _ _ raw h d offRaw

theorem prepared_decoded_frame (raw : RawTable) (h : Tables (domain a Q))
    (i : Fin (decoded a Q input).N) (k : Salt × Message) :
    let x := (decoded a Q input).dec raw h i
    let y := prepared a Q sk adv hd outside sites saltCover raw h x.1 x.2.1
    (match x.2.2.2.2 with
    | none => observedWords a Q y k
    | some f => f (k, frameDecoder a Q input raw h x.1 (observedWords a Q y k))) =
      observedWords a Q h k := by
  intro x y
  have same := prepared_frame a Q sk adv hd outside sites saltCover raw h x.1 x.2.1 k
  change observedWords a Q y k = observedWords a Q h k at same
  cases on : frameLive a Q input h x.1 with
  | false =>
    rw [decoded_inactive_frame a Q input raw h i on]
    exact same
  | true =>
    obtain ⟨f, option, value⟩ := decoded_live_frames a Q input raw h i on
    rw [option]
    change f (k, frameDecoder a Q input raw h x.1 (observedWords a Q y k)) = observedWords a Q h k
    exact (congrArg (fun w => f (k, frameDecoder a Q input raw h x.1 w)) same).trans (value k)

#print axioms canonical_mean
#print axioms prepared_frame
#print axioms prepared_decoded_frame

end
end Uniform2752.Reader.Prep.Measure.DecodedColumnLaw
