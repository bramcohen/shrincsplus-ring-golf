import Uniform2754ChainWarmProofTraceMerge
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

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace RoundedRates
namespace Send
open PhysicalSum.ChainRim.Temperature (joint)

def sent (s : Marked) (n t h c z : ℕ) : Marked :=
  ⟨⟨s.base.lit+n,s.base.one,s.base.two-t,s.base.three-c⟩,
    s.one,s.two-h,s.three-z⟩

def lastCharge (u k q : ℕ) (d : Fin 4) (W : Library) (D : EndCharges)
    (m : Mask) (j : ℕ) (r : Marked) :=
  Adjusted.close u k q D (r.step j 0 0 0 0) (PhysicalSum.ChainRim.Temperature.joint W q d r m j 0 0 0 0 0 0)

theorem same (u k q : ℕ) (d : Fin 4) (W : Library) (D : EndCharges)
    (m : Mask) (s : Marked) (j n t h c z tag : ℕ) :
    Adjusted.close u k q D (s.step j n t h tag) (PhysicalSum.ChainRim.Temperature.joint W q d s m j n t h c z tag) =
      lastCharge u k q d W D m j (sent s n t h c z) := by
  rfl

def pay (u k q : ℕ) (d : Fin 4) (W : Library) (A : PairCharges) (D : EndCharges)
    (s : Marked) :=
  ∑ m ∈ Bands.first d, Offset.planned s (q-s.base.size) (current u 7) fun n t h c z =>
    if n < k then
      ∑ j ∈ range (s.base.lit+n+1),
        (A 7 m s.base.lit n t j false + A 7 m s.base.lit n t j true) *
          lastCharge u k q d W D m j (sent s n t h c z)
    else 0

theorem pooling (u k q : ℕ) (d : Fin 4) (W : Library) (A : PairCharges) (D : EndCharges)
    (s : Marked) :
    Adjusted.pooled u k q d A D s (PhysicalSum.ChainRim.Temperature.joint W q d) = pay u k q d W A D s := by
  simp only [Adjusted.pooled,Adjusted.pairedStep,pay,same,add_mul]

theorem read (q : ℕ) (d : Fin 4) (s : Marked) :
    RoundedRates.terminal q d (.inl s) = pay 16 26 q d sharedRaw.expand
      (lanes shelf (2^500) 16) (finalLane HistU16B8N1.catalogue (2^500)) s := by
  simp only [RoundedRates.terminal,eval,fine,pooling]

#print axioms read
