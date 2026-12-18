import Uniform2754ChainWarmProofTraceContract
import Uniform2754ChainWarmProofTraceOffset
import Uniform2754ChainWarmProofTraceTicket
import Uniform2754ChainWarmProofPrune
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

namespace Forward.RoundedRates.Send

/-- Single joint price at the second turn, with a replaceable ticket evaluator. -/
def purchase (q k : ℕ) (d : Fin 4) (m : Mask) (j : ℕ) (r : Marked)
    (f : Ticket → Mask → Mask → ℚ) :=
  let w := r.step j 0 0 0 0
  let b := q-w.base.size
  ∑ v : Mask, ∑ x ∈ allowed w b, (edge w b x:ℚ) *
    shift x (fun n t h c z =>
      if n < k then f (receipt q d r j n t h c z) m v else 0)

theorem purchaseEq (u k q : ℕ) (d : Fin 4) (D : EndCharges) (m : Mask) (j : ℕ)
    (r : Marked) (hr : r.base.lit ≤ q) :
    lastCharge u k q d sharedRaw.expand D m j r =
      purchase q k d m j r (fun e => e.contract q d D) := by
  rw [finalEq _ _ _ _ _ _ _ _ hr,constantRate u 8 (by decide)]
  simp only [edgeSum,purchase]
  rfl

def collect (q k : ℕ) (d : Fin 4) (A : PairCharges) (s : Marked)
    (f : Ticket → Mask → Mask → ℚ) :=
  let b := q-s.base.size
  ∑ m ∈ Bands.first d, ∑ x ∈ allowed s b, (edge s b x:ℚ) *
    shift x (fun n t h c z =>
      if n < k then
        ∑ j ∈ range (s.base.lit+n+1),
          (A 7 m s.base.lit n t j false + A 7 m s.base.lit n t j true) *
            purchase q k d m j (sent s n t h c z) f
      else 0)

def admissible (q : ℕ) (s : Marked) :=
  s.two ≤ s.base.two ∧ s.three ≤ s.base.three ∧
    s.base.lit+s.base.two+s.base.three+(q-s.base.size) ≤ q

theorem collectEq (u k q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) (hs : admissible q s) :
    pay u k q d sharedRaw.expand A D s =
      collect q k d A s (fun e => e.contract q d D) := by
  simp only [pay,constantRate u 7 (by decide),edgeSum,collect]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro x hx
  simp only [allowed,mem_product,mem_range] at hx
  unfold admissible at hs
  have h : (sent s (x.1+x.2.1+(x.2.2.1+x.2.2.2.1)+x.2.2.2.2)
        (x.1+x.2.1) x.1 (x.2.2.1+x.2.2.2.1) x.2.2.1).base.lit ≤ q := by
    unfold sent
    dsimp
    omega
  simp only [shift,purchaseEq _ _ _ _ _ _ _ _ h]

#print axioms collectEq
