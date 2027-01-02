import ReaderInstalledSalt2752
import ReaderPMTuple2752
import Alias29ColumnSaltSwap
import SignLogInstalledGridBackground2752

/-! Actual salt sites with the independently restored start vector. -/
namespace Uniform2752.Reader.Prep.Measure.InstalledSaltMarginal

open ShrincsGolf Finset
open Alias29.U2754.Images (RawTable gather install read_installed request select untouched)
open Uniform2752.Reader.PM (replaceAt at_entry)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (saltQuery saltWire salt_value)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts start writeStart start_write write_back)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (installationSeed request_low saltPayload recover_install prodMean ignoreMean)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {D : Finset Query}

def saltSites (sk : SecretKey) (cover : ∀ m, saltQuery sk m ∈ D) : Message ↪ ↥D where
  toFun m := ⟨saltQuery sk m, cover m⟩
  inj' := by
    intro m n h
    have e := congrArg saltPayload (congrArg Subtype.val h)
    exact (saltWire sk m).2.2.symm.trans (e.trans (saltWire sk n).2.2)

def readStarts (e : Message ↪ ↥D) (h : Tables D) : Starts :=
  fun m => start (h (e m))

def restore (e : Message ↪ ↥D) (h : Tables D) (s : Starts) : Tables D :=
  replaceAt e h (fun m => writeStart (h (e m)) (s m))

theorem restore_at (e : Message ↪ ↥D) (h : Tables D) (s : Starts) (m : Message) :
    restore e h s (e m) = writeStart (h (e m)) (s m) :=
  at_entry e h _ m

theorem restore_off (e : Message ↪ ↥D) (h : Tables D) (s : Starts) (d : ↥D)
    (off : ¬ ∃ m, e m = d) : restore e h s d = h d :=
  dif_neg off

theorem read_restore (e : Message ↪ ↥D) (h : Tables D) (s : Starts) :
    readStarts e (restore e h s) = s := by
  funext m
  simp only [readStarts, restore_at, start_write]

theorem restore_back (e : Message ↪ ↥D) (h : Tables D) (s : Starts) :
    restore e (restore e h s) (readStarts e h) = h := by
  funext d
  by_cases on : ∃ m, e m = d
  · obtain ⟨m, rfl⟩ := on
    simp only [restore_at, readStarts, write_back]
  · rw [restore_off _ _ _ _ on, restore_off _ _ _ _ on]

def swapStarts (e : Message ↪ ↥D) : Equiv.Perm (Tables D × Starts) :=
  (show Function.Involutive (fun p : Tables D × Starts => (restore e p.1 p.2, readStarts e p.1)) from
    fun p => Prod.ext (restore_back e p.1 p.2) (read_restore e p.1 p.2)).toPerm

private theorem salt_low (sk : SecretKey) (m : Message) : (saltQuery sk m).2.toNat % 256 = 2 := by
  rw [salt_value]
  omega

theorem salt_ne_request (sk : SecretKey) (m : Message) (p : Alias29.U2754.Images.Address) :
    saltQuery sk m ≠ request (installationSeed sk) p := by
  intro eq
  have low := salt_low sk m
  rw [eq, request_low] at low
  omega

theorem restore_install (sk : SecretKey) (cover : ∀ m, saltQuery sk m ∈ D)
    (sites : ∀ p, request (installationSeed sk) p ∈ D) (raw : RawTable)
    (h : Tables D) (s : Starts) :
    install (installationSeed sk) D sites raw (restore (saltSites sk cover) h s) =
      restore (saltSites sk cover) (install (installationSeed sk) D sites raw h) s := by
  let e := saltSites sk cover
  let source := install (installationSeed sk) D sites raw h
  let y := restore e source s
  apply (recover_install D (installationSeed sk) sites y raw _).mpr
  constructor
  · symm
    calc
      gather (y ∘ select (installationSeed sk) D sites) =
          gather (source ∘ select (installationSeed sk) D sites) := by
        apply congrArg gather
        funext p
        exact restore_off e source s _ fun ⟨m, eq⟩ =>
          salt_ne_request sk m p (congrArg Subtype.val eq)
      _ = raw := read_installed (installationSeed sk) D sites raw h
  · intro d off
    change restore e h s d = restore e source s d
    by_cases hit : ∃ m, e m = d
    · obtain ⟨m, rfl⟩ := hit
      rw [restore_at, restore_at]
      have same : source (e m) = h (e m) :=
        untouched _ _ _ raw h _ (fun p eq => off ⟨p, eq⟩)
      rw [same]
    · rw [restore_off e h s d hit, restore_off e source s d hit]
      exact (untouched _ _ _ raw h d (fun p eq => off ⟨p, eq⟩)).symm

theorem installed_salt_mean (sk : SecretKey) (cover : ∀ m, saltQuery sk m ∈ D)
    (sites : ∀ p, request (installationSeed sk) p ∈ D) (raw : RawTable) (G : Tables D → ℚ) :
    (𝔼 p : Tables D × Starts,
      G (restore (saltSites sk cover) (install (installationSeed sk) D sites raw p.1) p.2)) =
      𝔼 h : Tables D, G (install (installationSeed sk) D sites raw h) := by
  refine (Fintype.expect_equiv (swapStarts (saltSites sk cover)) _
    (fun p => G (install (installationSeed sk) D sites raw p.1))
    (fun p => congrArg G (restore_install sk cover sites raw p.1 p.2).symm)).trans ?_
  rw [prodMean]
  simp only [ignoreMean]

def swapWords (e : Message ↪ ↥D) : Equiv.Perm (Tables D × (Message → BitVec 256)) :=
  (show Function.Involutive (fun p : Tables D × (Message → BitVec 256) =>
    (replaceAt e p.1 p.2, p.1 ∘ e)) from by
    intro p
    apply Prod.ext
    · funext d
      by_cases hit : ∃ m, e m = d
      · obtain ⟨m, rfl⟩ := hit
        exact at_entry e _ _ m
      · simp only [replaceAt, dif_neg hit]
    · funext m
      exact at_entry e p.1 p.2 m).toPerm

theorem replaceAway_install {J : Type} (e : J ↪ ↥D)
    (sd : BitVec 128) (sites : ∀ p, request sd p ∈ D)
    (disjoint : ∀ p, ¬ ∃ j, e j = select sd D sites p)
    (raw : RawTable) (h : Tables D) (w : J → BitVec 256) :
    install sd D sites raw (replaceAt e h w) =
      replaceAt e (install sd D sites raw h) w := by
  let y := install sd D sites raw h
  apply (recover_install D sd sites (replaceAt e y w) raw _).mpr
  constructor
  · symm
    calc
      gather (replaceAt e y w ∘ select sd D sites) =
          gather (y ∘ select sd D sites) := by
        apply congrArg gather
        exact funext fun p => dif_neg (disjoint p)
      _ = raw := read_installed sd D sites raw h
  · intro d off
    by_cases hit : ∃ m, e m = d
    · obtain ⟨m, rfl⟩ := hit
      exact (at_entry e h w m).trans (at_entry e y w m).symm
    · simp only [replaceAt, dif_neg hit]
      exact (untouched _ _ _ raw h d (fun p eq => off ⟨p, eq⟩)).symm

theorem replace_install (sk : SecretKey) (cover : ∀ m, saltQuery sk m ∈ D)
    (sites : ∀ p, request (installationSeed sk) p ∈ D) (raw : RawTable)
    (h : Tables D) (w : Message → BitVec 256) :
    install (installationSeed sk) D sites raw (replaceAt (saltSites sk cover) h w) =
      replaceAt (saltSites sk cover) (install (installationSeed sk) D sites raw h) w :=
  replaceAway_install (saltSites sk cover) (installationSeed sk) sites
    (fun p ⟨m, eq⟩ => salt_ne_request sk m p (congrArg Subtype.val eq)) raw h w

theorem installed_words_mean (sk : SecretKey) (cover : ∀ m, saltQuery sk m ∈ D)
    (sites : ∀ p, request (installationSeed sk) p ∈ D) (raw : RawTable) (G : Tables D → ℚ) :
    (𝔼 p : Tables D × (Message → BitVec 256),
      G (replaceAt (saltSites sk cover) (install (installationSeed sk) D sites raw p.1) p.2)) =
      𝔼 h : Tables D, G (install (installationSeed sk) D sites raw h) := by
  refine (Fintype.expect_equiv (swapWords (saltSites sk cover)) _
    (fun p => G (install (installationSeed sk) D sites raw p.1))
    (fun p => congrArg G (replace_install sk cover sites raw p.1 p.2).symm)).trans ?_
  rw [prodMean]
  simp only [ignoreMean]

#print axioms installed_words_mean
#print axioms swapStarts
#print axioms installed_salt_mean

end
end Uniform2752.Reader.Prep.Measure.InstalledSaltMarginal
