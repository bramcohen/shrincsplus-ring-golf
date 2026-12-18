import Uniform2754ChainLateProofCensus
import Uniform2754ChainRepairPhysicalBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset Cover Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

namespace LateCount.Full
variable {n j h : ℕ} {k : Fin 3}

/-- The old profile polynomial is certified through 30 markers only. Use
    the literal template count beyond that point to avoid truncation. -/
def wideCount (h m : ℕ) :=
  if m ≤ 30 then shapeCount h m else (templates h m).card

def wideBill (n j h : ℕ) (c : Fin 9) (M : ℕ → ℚ) :=
  (∑ m ∈ sizes n h c, (wideCount h m:ℚ) * M (degree h m)) * leafFactor n (j+1)

theorem sameSmall (n j h : ℕ) (c : Fin 9) (small : c.val < 8) (M : ℕ → ℚ) :
    wideBill n j h c M = projectedBill n j h c M := by
  unfold wideBill projectedBill
  congr 1
  apply sum_congr rfl
  intro m hm
  have hc : min 8 (m-3)=c.val := congrArg Fin.val (mem_filter.mp hm).2.1
  rw [wideCount,if_pos (by omega)]

theorem censusAll (k : Fin 3) (hn : 0<n) (hj : j<44) (hh : h≤11) (lo : 2≤h)
    (last : j+h≤46) (c : Fin 9) (M : ℕ → ℚ)
    (bound : ∀ d ≤ n, total (grid n) (census k hn hj) k n j d ≤ M d) :
    occurrenceCost (completeClass j h hh c) k n ≤ wideBill n j h c M := by
  let s := regions k hn hj
  let v := representative k hn hj
  have upper (d : ℕ) (hd : d≤n) :
      Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d := by
    refine le_trans ?_ (bound d hd)
    refine fromFunded s v (fun x H => leave _ (exactSnapshot (v x H)).keep)
      (regionLabel k hn hj) (grid n) (census k hn hj)
      (fun x H _ => inGrid _) (fun x H _ => (exactSnapshot _).rates) ?_ d
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro x
    apply sum_le_sum
    intro H hH
    have eq := (represents k hn hj x (mem_filter.mp hH).1).1
    rw [eq]
    exact le_rfl
  have nn (d : ℕ) (hd : d≤n) : 0 ≤ M d :=
    le_trans (sum_nonneg fun p _ => mul_nonneg (censusNN k hn hj p)
      (mul_nonneg (by norm_num) (p.quoteNN ..))) (bound d hd)
  refine (afterLeaf (A:=prior k j) (by omega) hh c observed (fun _ _ e => e.1.1.2)
    _ (fun x m _ => earlier (s x) (v x) m (prior k j x) hh last (regionCover k hn hj x))).trans ?_
  rw [wideBill,←mul_assoc,meanSum,mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  apply sum_le_sum
  intro m hm
  have hd := (mem_filter.mp hm).2.2
  have step : (templates h m).card ≤ wideCount h m := by
    unfold wideCount
    split
    · exact shapeBound h m lo hh (by assumption)
    exact le_rfl
  rw [avgTimes,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (upper _ hd) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr step) (nn _ hd))

end LateCount.Full
namespace OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount
theorem momentTest {k : Fin 3} {n j : ℕ} (hn : 0<n) (hj : j<26)
    (c : Fin 9) (M : ℕ → ℚ)
    (bound : ∀ d ≤ n, Full.total (Full.grid n) (Full.census k hn (show j<44 by omega)) k n j d ≤ M d) :
    tested k n j (by omega) c (Full.wideBill n j 11 c M) := by
  right
  have hs : span j = 11 := min_eq_left (by omega : 11 ≤ 45-j)
  rw [←hs]
  exact Full.censusAll (h:=span j) k hn (show j<44 by omega) (span_le j) (by omega) (by omega) c M bound
#print axioms momentTest
end OrbitLimits.Suffix.AnyCut.Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
