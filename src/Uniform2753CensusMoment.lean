import Uniform2753Moment
import Uniform2754ChainLateProofCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

open Forest Forest.Walk

variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census

/-- A single upper bound for the profile masses supplies all gap classes.
    The numeric bound can be tightened separately without changing the cover. -/
theorem censusMoment (c : PooledRows.Cell) (j g : ℕ) (hj : j < 44)
    (mass : LateCount.Full.Profile → ℚ)
    (upper : ∀ p ∈ LateCount.Full.grid (c.2.val+1), LateCount.Full.census c.1 (Nat.succ_pos c.2.val) hj p ≤ mass p) :
    MomentCover c j g (LateCount.Full.total (LateCount.Full.grid (c.2.val+1)) mass c.1 (c.2.val+1) j) := by
  rcases c with ⟨k,i⟩
  let hn := Nat.succ_pos i.val
  refine ⟨LateCount.Full.Region (i.val+1), fun x b => LateCount.Full.prior k j x b,
    LateCount.Full.regions k hn hj, LateCount.Full.representative k hn hj, LateCount.Full.observed, fun _ _ e => e.1.1.2,
    LateCount.Full.regionCover k hn hj, ?_, ?_⟩
  · intro d _
    exact sum_nonneg fun p hp => mul_nonneg ((LateCount.Full.censusNN k hn hj p).trans (upper p hp))
      (mul_nonneg (by norm_num) (p.quoteNN ..))
  intro d _
  refine LateCount.Full.fromFunded (LateCount.Full.regions k hn hj) (LateCount.Full.representative k hn hj)
    (fun x H => LateCount.Full.leave _ (LateCount.Full.exactSnapshot (LateCount.Full.representative k hn hj x H)).keep)
    (LateCount.Full.regionLabel k hn hj) (LateCount.Full.grid (i.val+1)) mass
    (fun x H _ => LateCount.Full.inGrid _) (fun x H _ => (LateCount.Full.exactSnapshot _).rates) ?_ d
  intro p hp
  refine le_trans ?_ (upper p hp)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro H hH
  have eq := (LateCount.Full.represents k hn hj x (mem_filter.mp hH).1).1
  rw [eq]
  exact le_rfl
#print axioms censusMoment
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
