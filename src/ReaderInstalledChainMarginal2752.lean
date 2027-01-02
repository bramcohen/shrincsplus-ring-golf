import Uniform2752ReaderPhysicalSchedule
import SignLogInstalledGridCapacity2752
import ReaderQuarterShift2752
import ReaderPMInstall2752

/-! The concrete chain schedule preserves the installed source table law. -/
namespace Uniform2752.Reader.Prep.Measure.InstalledChainMarginal

open ShrincsGolf Finset
open Alias29.U2754.Images (Address RawTable gather install read_installed request select)
open Uniform2752.Reader.PlaceLayers (allSched allSched_cls cls_prfL total)
open Uniform2752.Reader.Schedule (Sched)
open Uniform2752.Reader.QuarterShift (phiShiftEquiv phiShift_off_quarter)
open Uniform2752.Reader.PM (request_ne_ring)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open Uniform2752.Reuse.Mask (runDomain2752)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (finiteSchedule)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (installationSeed onSite recover_install)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable (D : Finset Query) (sd : BitVec 128) (cover : ∀ p, request sd p ∈ D)

def gatherAt (x : Tables D) : RawTable := gather (x ∘ select sd D cover)

abbrev RawFibre (raw : RawTable) := {x : Tables D // gatherAt D sd cover x = raw}
abbrev BankWords := {d : D // onSite D sd d} → BitVec 256

def splitInstallation (raw : RawTable) : Tables D ≃ RawFibre D sd cover raw × BankWords D sd where
  toFun x := (⟨install sd D cover raw x, read_installed sd D cover raw x⟩, fun d => x d.val)
  invFun t := fun d => if h : onSite D sd d then t.2 ⟨d, h⟩ else t.1.val d
  left_inv x := by
    funext d
    by_cases atSite : onSite D sd d
    · exact dif_pos atSite
    · exact (dif_neg atSite).trans
        (Alias29.U2754.Images.untouched sd D cover raw x d
          (fun p eq => atSite ⟨p, eq⟩))
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      exact (recover_install D sd cover t.1.val raw _).mpr
        ⟨t.1.property.symm, fun d h => dif_neg h⟩
    · funext d
      exact dif_pos d.property

def liftPlacement (raw : RawTable) (p : Equiv.Perm (Tables D))
    (fixed : ∀ x, gatherAt D sd cover (p x) = gatherAt D sd cover x) : Equiv.Perm (Tables D) :=
  let split := splitInstallation D sd cover raw
  let onFibre : Equiv.Perm (RawFibre D sd cover raw) :=
    p.subtypeEquiv (fun x => by change gatherAt D sd cover (p x) = raw ↔ _; rw [fixed x])
  (split.trans (Equiv.prodCongr onFibre (Equiv.refl _))).trans split.symm

theorem install_liftPlacement (raw : RawTable) (p : Equiv.Perm (Tables D))
    (fixed : ∀ x, gatherAt D sd cover (p x) = gatherAt D sd cover x) (x : Tables D) :
    install sd D cover raw (liftPlacement D sd cover raw p fixed x) = p (install sd D cover raw x) := by
  let split := splitInstallation D sd cover raw
  let onFibre : Equiv.Perm (RawFibre D sd cover raw) :=
    p.subtypeEquiv (fun x => by change gatherAt D sd cover (p x) = raw ↔ _; rw [fixed x])
  exact congrArg (fun v : RawFibre D sd cover raw × BankWords D sd => v.1.val)
    (split.apply_symm_apply (Equiv.prodCongr onFibre (Equiv.refl _) (split x)))

theorem mean_of_gather_fixed (raw : RawTable) (p : Equiv.Perm (Tables D))
    (fixed : ∀ x, gatherAt D sd cover (p x) = gatherAt D sd cover x) (G : Tables D → ℚ) :
    (𝔼 x : Tables D, G (p (install sd D cover raw x))) =
      𝔼 x : Tables D, G (install sd D cover raw x) := by
  refine Fintype.expect_equiv (liftPlacement D sd cover raw p fixed) _ _ fun x => ?_
  exact congrArg G (install_liftPlacement D sd cover raw p fixed x).symm

theorem gather_quarter (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (seed : Loc → BitVec 256) (x : Tables D) :
    gatherAt D sd cover (phiShiftEquiv D book seed x) = gatherAt D sd cover x := by
  apply congrArg gather
  funext p
  apply phiShift_off_quarter
  rintro ⟨r, _, eq⟩
  exact request_ne_ring sd p r eq.symm

variable (sk : SecretKey) (adv : Adversary Alias29.U2752.images2752.sizes)
    (hd : runDomain2752 adv ⊆ D) (outside : Query → BitVec 256)
    (sites : ∀ p, request (installationSeed sk) p ∈ D)

abbrev place := (finiteSchedule sk adv D hd outside).placeUpTo total

theorem gather_place (x : Tables D) :
    gatherAt D (installationSeed sk) sites (place D sk adv hd outside x) =
      gatherAt D (installationSeed sk) sites x := by
  apply congrArg gather
  funext p
  apply (finiteSchedule sk adv D hd outside).unchanged total
  change (allSched sk).cls (request (installationSeed sk) p) = none
  rw [allSched_cls]
  exact cls_prfL false p.1.1.val p.1.2.1.val p.1.2.2.val p.2.val (installationSeed sk)

theorem installed_mean (raw : RawTable) (G : Tables D → ℚ) :
    (𝔼 x : Tables D, G (place D sk adv hd outside (install (installationSeed sk) D sites raw x))) =
      𝔼 x : Tables D, G (install (installationSeed sk) D sites raw x) :=
  mean_of_gather_fixed D (installationSeed sk) sites raw (place D sk adv hd outside)
    (gather_place D sk adv hd outside sites) G

theorem installed_chain_quarter_mean (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (seed : Loc → BitVec 256) (raw : RawTable) (G : Tables D → ℚ) :
    (𝔼 x : Tables D, G (phiShiftEquiv D book seed
      (place D sk adv hd outside (install (installationSeed sk) D sites raw x)))) =
      𝔼 x : Tables D, G (install (installationSeed sk) D sites raw x) :=
  mean_of_gather_fixed D (installationSeed sk) sites raw
    ((place D sk adv hd outside).trans (phiShiftEquiv D book seed))
    (fun x => (gather_quarter D (installationSeed sk) sites book seed (place D sk adv hd outside x)).trans
      (gather_place D sk adv hd outside sites x)) G

#print axioms install_liftPlacement
#print axioms gather_place
#print axioms installed_mean
#print axioms installed_chain_quarter_mean

end
end Uniform2752.Reader.Prep.Measure.InstalledChainMarginal
