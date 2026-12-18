import Uniform2754ChainLateProofJoint
import Uniform2754ChainLateProofPairDuty
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def oneSlotCost (j : ℕ) (q : Fin 11 → Fin n → Choice) (b : Fin 11) (d : Mask) :=
  if 4*b.val ≤ j then Single.digitCost b (j-4*b.val) d (q b) else 1

theorem slotNN (j : ℕ) (q : Fin 11 → Fin n → Choice) (b : Fin 11) (d : Mask) :
    0 ≤ oneSlotCost j q b d := by
  unfold oneSlotCost
  split
  · rw [← Single.averageTest]
    unfold avg
    exact div_nonneg (sum_nonneg fun z _ => by unfold Masks.ind;split <;> norm_num)
      (by positivity)
  · exact zero_le_one

theorem vecPrice (j : ℕ) (q : Fin 11 → Fin n → Choice) (d : Pattern) :
    rankCost j q (fun b => {d b}) = ∏ b, oneSlotCost j q b (d b) := by
  simp only [rankCost,sum_singleton,oneSlotCost]

theorem jointBetter (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ)
    (r : Fin n → ℕ) (q : Fin 11 → Fin n → Choice) :
    jointPrice k x y j r q ≤ rankCost j q (pairedMasks k x y j r) := by
  let sets := fun b : Fin 11 => if 4*b.val ≤ j then pairedMasks k x y j r b else ({∅} : Finset Mask)
  have sub : jointMasks k x y j r ⊆ Fintype.piFinset sets := by
    intro d m
    obtain ⟨a,ha,rfl⟩ := mem_image.mp m
    apply Fintype.mem_piFinset.mpr
    intro b
    unfold sets
    split
    · exact mem_image.mpr ⟨a,ha,rfl⟩
    · rename_i h
      apply mem_singleton.mpr
      ext i
      simp only [doubles,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro ⟨lt,_⟩
      omega
  have eq : rankCost j q (pairedMasks k x y j r) =
      ∏ b, ∑ d ∈ sets b, oneSlotCost j q b d := by
    apply prod_congr rfl
    intro b _
    by_cases h : 4*b.val ≤ j <;> simp [sets,oneSlotCost,h]
  rw [eq,prod_univ_sum]
  unfold jointPrice
  simp_rw [vecPrice]
  exact sum_le_sum_of_subset_of_nonneg sub
    (fun d _ _ => prod_nonneg fun b _ => slotNN j q b (d b))

theorem jointFilter {y : Bucket n} {d : Pattern} {r : Fin n → ℕ}
    (m : d ∈ jointMasks k x y j r) (b c : Fin 11) (next : c.val=b.val+1) :
    (needMask (Reentry.Paired.pending (d b)) (d c)).card * 2 ≤
      (univ.filter (fun i => 4*c.val < r i)).card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp m
  rw [← pendingIff a b c next]
  exact pairCount (mem_filter.mp ha).2 c

#print axioms jointBetter
#print axioms jointFilter
def jointBill (k : Fin 3) (n j : ℕ) (p : Profile) :=
  Load.unitCap k * avg (fun x => avg (fun y : Bucket n =>
    ∑ r ∈ endSet k x y j p, costAt k x y j p r * jointCharge k x y j p r))

theorem jointCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ jointBill k n j p ∧ jointBill k n j p ≤ pathBill k n j p := by
  rw [rankCensus,jointBill,pathBill]
  constructor
  · exact mul_le_mul_of_nonneg_left (avgMono fun x => avgMono fun y =>
      jointTally k hn hj p x y) (Load.capPos _)
  · apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro x
    apply avgMono
    intro y
    apply sum_le_sum
    intro r hr
    rw [jointCharge,physicalMass,dif_pos hr,dif_pos hr]
    exact mul_le_mul_of_nonneg_left (jointBetter k x y j r _) (chargedEnd hr).1

#print axioms jointCensus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem jointCell (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val) :
    cell j k i ≤ direct j k i +
      (if needsProjection j i then profileBill j k i (jointBill k (i.val+1) j.val) else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj _ (fun _ p _ => (jointCensus k (Nat.succ_pos i.val) j.isLt p).1)

theorem jointPriceCell (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val)
    (mass : LateCount.Full.Profile → ℚ)
    (upper : needsProjection j i → ∀ p ∈ LateCount.Full.grid (i.val+1),
      jointBill k (i.val+1) j.val p ≤ mass p) :
    cell j k i ≤ direct j k i + (if needsProjection j i then profileBill j k i mass else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj mass fun h p m =>
    ((jointCensus k (Nat.succ_pos i.val) j.isLt p).1).trans (upper h p m)

#print axioms jointCell
#print axioms jointPriceCell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
