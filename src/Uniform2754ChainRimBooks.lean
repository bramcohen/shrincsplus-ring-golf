import Uniform2754ChainRimBinsU16B0N0
import Uniform2754ChainRimHistU16B1N0
import Uniform2754ChainRimHistU32B1N0
import Uniform2754ChainRimHistU64B1N0
import Uniform2754ChainRimHistU16B7N0
import Uniform2754ChainRimBinsU16B0N2
import Uniform2754ChainRimHistU16B1N2
import Uniform2754ChainRimHistU32B1N2
import Uniform2754ChainRimHistU64B1N2
import Uniform2754ChainRimHistU16B7N2
import Uniform2754ChainRimHistU16B8N1
import Uniform2754ChainRimAction
import Mathlib.Algebra.Polynomial.Degree.Lemmas
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack












open _root_.Short2755.Primary.RootGame.Alias29.Geometry

def shelf : Shelf := fun u b n =>
  if b=0 then (if n=0 then HistU16B0N0.catalogue else HistU16B0N2.catalogue)
  else if b=1 then
    if u=16 then (if n=0 then HistU16B1N0.catalogue else HistU16B1N2.catalogue)
    else if u=32 then (if n=0 then HistU32B1N0.catalogue else HistU32B1N2.catalogue)
    else (if n=0 then HistU64B1N0.catalogue else HistU64B1N2.catalogue)
  else (if n=0 then HistU16B7N0.catalogue else HistU16B7N2.catalogue)

theorem allRanks (u : ℕ) (b : Fin 11) (hb : b.val < 8) (n : ℕ) (hn : n=0 ∨ n=2) :
    Listed (shelf u b n) u b n := by
  by_cases z : b=0
  · subst b
    rcases hn with rfl|rfl
    · exact rootListed HistU16B0N0.checked
    exact rootListed HistU16B0N2.checked
  by_cases a : b=1
  · subst b
    by_cases t : u=16
    · subst u
      rcases hn with rfl|rfl
      · exact HistU16B1N0.checked
      exact HistU16B1N2.checked
    by_cases v : u=32
    · subst u
      rcases hn with rfl|rfl
      · exact HistU32B1N0.checked
      exact HistU32B1N2.checked
    simp only [shelf,if_neg z,if_pos rfl,if_neg t,if_neg v]
    rcases hn with rfl|rfl
    · exact secondListed t v HistU64B1N0.checked
    exact secondListed t v HistU64B1N2.checked
  simp only [shelf,if_neg z,if_neg a]
  rcases hn with rfl|rfl
  · exact middleListed (by omega) hb HistU16B7N0.checked
  exact middleListed (by omega) hb HistU16B7N2.checked

theorem directRanks {unit : ℕ} (hu : 0 < unit) (J : Finset Band) (Y : Tables) :
    (∑ j ∈ J,tableCost (directEstimate j Y)) ≤
      tableCost (accountRate (lanes shelf unit) (finalLane HistU16B8N1.catalogue unit) Y) :=
  accountBound _ _ (ledger allRanks HistU16B8N1.checked hu) J Y
#print axioms allRanks
#print axioms directRanks

