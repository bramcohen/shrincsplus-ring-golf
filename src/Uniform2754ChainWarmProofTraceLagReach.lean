import Uniform2754ChainWarmProofTraceLag
import Uniform2754ChainWarmProofTraceCollect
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
namespace Sleep
open Assignment

def emit (s : Marked) (x : Turn) :=
  sent s (x.1+x.2.1+(x.2.2.1+x.2.2.2.1)+x.2.2.2.2) (x.1+x.2.1) x.1
    (x.2.2.1+x.2.2.2.1) x.2.2.1

def issue (q : ℕ) (d : Fin 4) (r : Marked) (j : ℕ) (x : Turn) :=
  receipt q d r j (x.1+x.2.1+(x.2.2.1+x.2.2.2.1)+x.2.2.2.2) (x.1+x.2.1) x.1
    (x.2.2.1+x.2.2.2.1) x.2.2.1

theorem emitSound {q : ℕ} {s : Marked} (hs : Sound s q) {x : Turn}
    (hx : x ∈ Send.allowed s (q-s.base.size)) : Sound (emit s x) q := by
  simp only [Send.allowed,mem_product,mem_range,emit,sent,Sound,Counts.size] at *
  omega

theorem issued {q : ℕ} {r : Marked} (hr : Sound r q) {j : ℕ} (hj : j ≤ r.base.lit)
    {x : Turn} (hx : x ∈ Send.allowed (r.step j 0 0 0 0) (q-(r.step j 0 0 0 0).base.size))
    (d : Fin 4) : Fits q (issue q d r j x) := by
  simp only [Send.allowed,mem_product,mem_range,Sound,Counts.size,Marked.step,Counts.advance] at hr hx
  constructor <;> simp only [issue,receipt] <;> omega

theorem agree (q k : ℕ) (d : Fin 4) (A : PairCharges) (s : Marked)
    (hs : Sound s q) (f g : Ticket → Mask → Mask → ℚ)
    (h : ∀ e m v,Fits q e → f e m v = g e m v) :
    Send.collect q k d A s f = Send.collect q k d A s g := by
  simp only [Send.collect,shift]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro x hx
  congr 1
  split
  · apply sum_congr rfl
    intro j hj
    have hr := emitSound hs hx
    have hj' : j ≤ (emit s x).base.lit := Nat.le_of_lt_succ (mem_range.mp hj)
    congr 1
    simp only [purchase,shift]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro z hz
    congr 1
    split
    · exact h (issue q d (emit s x) j z) m v (issued hr hj' hz d)
    rfl
  rfl

#print axioms agree
#print axioms issued
