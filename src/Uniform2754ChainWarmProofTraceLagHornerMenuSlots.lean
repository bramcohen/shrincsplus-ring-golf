import Uniform2754ChainWarmProofTraceLagHornerMenuEnvelope
import Uniform2754ChainWarmProofMenuPack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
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

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}

namespace Menus
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu
open _root_.Uniform2754.Small.Packed (limb)

def decode (V : ℕ → ℕ) (s e j : ℕ) := limb (BatchMenu.radix e) (V e) (s*(e+1)+j)

def verified (w : BatchMenu.Stream) (n z : ℕ) := w n 1 < BatchMenu.radix n ∧ w n (BatchMenu.radix n) = z

theorem frontExact {q k : ℕ} {d : Fin 4} {m : Mask} {big : Bool}
    (V : ℕ → ℕ) (hq : q ≤ 12)
    (h : ∀ n ≤ q-k,verified (BatchMenu.front n q d k m big) n (V n))
    (n j : ℕ) (hn : n ≤ q-k) (hj : j ≤ n) :
    frontRow q d k m big n j = decode V 0 n j := by
  unfold frontRow
  rw [if_neg (by omega)]
  dsimp only
  rw [frontRead _ _ _ _ _ _ _ hj (h n hn).1,pull,(h n hn).2]
  rfl

theorem backExact {q k : ℕ} {m : Mask} {big : Bool}
    (V : ℕ → ℕ) (hq : q ≤ 12)
    (h : ∀ n ≤ q,verified (BatchMenu.back n q k m big) n (V n))
    (n s j : ℕ) (hn : n ≤ q) (hs : s ≤ n) (hj : j ≤ n) :
    backRow q k m big s n j = decode V s n j := by
  unfold backRow
  rw [if_neg (by omega)]
  rw [backRead _ _ _ _ _ _ _ hs hj (h n hn).1,pull,(h n hn).2]
  rfl

#print axioms frontExact
#print axioms backExact
