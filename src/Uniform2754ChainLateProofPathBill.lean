import Uniform2754ChainLateProofGeometry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def matchesRow (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ)
    (j : ℕ) (q : Fin 11 → Fin n → Choice) :=
  ∀ b : Fin 11, ∀ i : Fin 4, 4*b.val+i.val ≤ j → ∀ l,
    cutEvent k x (y l) (r l) (4*b.val+i.val) = (q b l).run.atSlot i.val

theorem sameCost {y : Bucket n} {r : Fin n → ℕ} {q q' : Fin 11 → Fin n → Choice}
    (m : matchesRow k x y r j q) (m' : matchesRow k x y r j q')
    (M : Fin 11 → Finset Mask) : rankCost j q M = rankCost j q' M := by
  unfold rankCost
  apply prod_congr rfl
  intro b _
  split
  · rename_i hb
    apply sum_congr rfl
    intro d _
    rw [← Single.averageTest,← Single.averageTest]
    apply congrArg avg
    funext z
    apply congrArg Masks.ind
    apply propext
    unfold ShortMask
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    have e : hitAt b (q b) z i ↔ hitAt b (q' b) z i := by
      unfold hitAt
      apply exists_congr
      intro l
      rw [← m b i (by omega) l, m' b i (by omega) l]
    rw [e]
  · rfl

theorem chooseRuns {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (mem : r ∈ endSet k x y j p) :
    ∃ q, matchesRow k x y r j q := by
  obtain ⟨a,g⟩ := (mem_filter.mp mem).2.1
  choose v hv eq using fun (b : Fin 11) l => shapeAt k x (y l) (4*b.val) (r l) j (g.1 l).2.2.2
  exact ⟨fun b l => .plain (v b l),fun b i h l => eq b l i.val i.isLt h⟩

def physicalMass (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile)
    (r : Fin n → ℕ) :=
  if m : r ∈ endSet k x y j p then
    rankCost j (chooseRuns m).choose (pairedMasks k x y j r) else 0

def pathBill (k : Fin 3) (n j : ℕ) (p : Profile) :=
  Load.unitCap k * avg (fun x => avg (fun y : Bucket n =>
    ∑ r ∈ endSet k x y j p, costAt k x y j p r * physicalMass k x y j p r))

theorem byPaths (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ pathBill k n j p := by
  rw [rankCensus,pathBill]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply avgMono
  intro y
  apply physicalTally
  intro r m q _ g
  rw [physicalMass,dif_pos m]
  exact (sameCost g (chooseRuns m).choose_spec _).le

#print axioms byPaths
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem pathCell (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val) :
    cell j k i ≤ direct j k i +
      (if needsProjection j i then profileBill j k i (pathBill k (i.val+1) j.val) else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj _ (fun _ p _ => byPaths k (Nat.succ_pos i.val) j.isLt p)

theorem pathPrice (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val)
    (mass : LateCount.Full.Profile → ℚ)
    (upper : needsProjection j i → ∀ p ∈ LateCount.Full.grid (i.val+1),
      pathBill k (i.val+1) j.val p ≤ mass p) :
    cell j k i ≤ direct j k i + (if needsProjection j i then profileBill j k i mass else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj mass fun h p m =>
    (byPaths k (Nat.succ_pos i.val) j.isLt p).trans (upper h p m)

#print axioms pathCell
#print axioms pathPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
