import Uniform2754ChainWarmProofTraceLagJoin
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
variable {i : Fin 28}

/-- Compute an admitted first mask once for every compatible limit. -/
def supported (T : Frames i) (d : Fin 4) : Weights :=
  fun count _ m p k => if m ∈ Bands.first d then spectra T d count m p k else 0

theorem supportedBound (T : Frames i) (d : Fin 4) (count lim : ℕ) (m : Mask) (p : ℕ)
    (k : LagKey) (hk : allowedLag (i.val+1) 26 count lim p k) :
    foldedWeight T d count lim m p k ≤ supported T d count lim m p k := by
  unfold supported
  split
  next h => exact spectraBound T d count lim m p k h hk
  next h => simp [foldedWeight,singletonTurn,h]

theorem priceMass (T : Frames i) (d : Fin 4) (a : Item) :
    massAt T d a ≤ computedMass (i.val+1) (supported T d) a :=
  computedBound T d _ a (fun k hk => supportedBound T d _ _ _ _ k (mem_filter.mp hk).2.1)

variable {κ : Type} [DecidableEq κ]

def evaluated (T : Frames i) (d : Fin 4) (K : Item → κ) (k : κ) :=
  ∑ a ∈ (activeKeys (i.val+1)).filter (fun a => K a = k),
    computedMass (i.val+1) (supported T d) a

theorem evaluatedBound (T : Frames i) (d : Fin 4) (h : 5 ≤ i.val+1)
    (K : Item → κ) (S : Finset κ) (U V : κ → ℚ)
    (inside : ∀ a ∈ activeKeys (i.val+1), K a ∈ S)
    (prices : ∀ a ∈ activeKeys (i.val+1),menuAt (i.val+1) d a ≤ U (K a))
    (nn : ∀ k ∈ S, 0 ≤ U k)
    (mass : ∀ k ∈ S,evaluated T d K k ≤ V k) :
    jointCost T d ≤ ∑ k ∈ S,U k * V k := by
  refine groupedBound T d h K S U V inside prices nn ?_
  intro k hk
  apply le_trans _ (mass k hk)
  exact sum_le_sum (fun a _ => priceMass T d a)

def quoted (T : Frames i) (d : Fin 4) (U : Item → ℚ) :=
  ∑ a ∈ activeKeys (i.val+1), U a * computedMass (i.val+1) (supported T d) a

theorem quotedBound (T : Frames i) (d : Fin 4) (h : 5 ≤ i.val+1)
    (U : Item → ℚ)
    (prices : ∀ a ∈ activeKeys (i.val+1),menuAt (i.val+1) d a ≤ U a)
    (nn : ∀ a ∈ activeKeys (i.val+1),0 ≤ U a) :
    jointCost T d ≤ quoted T d U := by
  apply (keysBound T d h).trans
  apply sum_le_sum
  intro a ha
  exact mul_le_mul (prices _ ha) (priceMass T d a)
    (evalNN T d (Send.Shared.paymentNN _ _ _ _ _)) (nn _ ha)

#print axioms quotedBound
#print axioms evaluatedBound

theorem lagPriced (T : Frames i) (h : 5 ≤ i.val+1)
    (U : Fin 4 → Item → ℚ) (values : Fin 4 → ℚ) (fallback x : ℚ)
    (menu : ∀ d a, a ∈ activeKeys (i.val+1) → menuAt (i.val+1) d a ≤ U d a)
    (nn : ∀ d a, a ∈ activeKeys (i.val+1) → 0 ≤ U d a)
    (cert : ∀ d,quoted T d (U d) ≤ values d)
    (remaining : withheld T ≤ fallback)
    (invoice : (∑ d : Fin 4,values d) + fallback ≤ x) :
    Tight.Witness (2^500) i x :=
  assembled T (by omega) x ((add_le_add
    (sum_le_sum (fun d _ => (quotedBound T d h (U d) (menu d) (nn d)).trans (cert d)))
    remaining).trans invoice)

#print axioms lagPriced
