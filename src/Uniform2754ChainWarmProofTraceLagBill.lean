import Uniform2754ChainWarmProofTraceLagSparse
import Uniform2754ChainWarmProofTraceLagRaw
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
open WarmCore.Intake (Occupancy)

open Send.Sleep
variable {i : Fin 28}

def asPoint (s : Marked) : WarmCore.Intake.Light.Lag.Point :=
  ⟨s.base.lit,s.base.one,s.base.two,s.base.three,s.one,s.two,s.three⟩
def marked (t : WarmCore.Intake.Light.Lag.Point) : Marked := ⟨⟨t.k,t.i,t.g,t.c⟩,t.F,t.G,t.C⟩
theorem restored (s : Marked) : marked (asPoint s) = s := by rfl

theorem recorded (q : ℕ) (W : Occupancy) (s : Marked) (hs : Sound s q)
    (h : 0 < weight W s) : (asPoint s,weight W s) ∈ WarmCore.Intake.Light.Lag.records q W := by
  simp only [Sound,Counts.size] at hs
  simp only [WarmCore.Intake.Light.Lag.records,WarmCore.Intake.Light.Lag.row,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  refine ⟨s.base.lit,by omega,s.base.one,by omega,s.base.two,by omega,s.base.three,by omega,
    s.one,by omega,s.two,by omega,s.three,by omega,?_⟩
  change (if weight W s = 0 then none else some (asPoint s,weight W s)) = _
  rw [if_neg (Nat.ne_of_gt h)]

def bill (R : List (WarmCore.Intake.Light.Lag.Point × ℕ)) (f : Marked → ℚ) :=
  (R.map fun a => (a.2:ℚ) * f (marked a.1)).sum

theorem billBound (R : List (WarmCore.Intake.Light.Lag.Point × ℕ)) (f : Marked → ℚ) (hf : ∀ s,0 ≤ f s)
    (S : Finset Marked) (w : Marked → ℕ) (h : ∀ s ∈ S,0 < w s → (asPoint s,w s) ∈ R) :
    ∑ s ∈ S,(w s:ℚ)*f s ≤ bill R f := by
  classical
  induction R generalizing S with
  | nil =>
    have he (s) (hs : s ∈ S) : w s = 0 := by
      by_contra hn
      exact List.not_mem_nil (h s hs (Nat.pos_of_ne_zero hn))
    rw [sum_eq_zero (fun s hs => by rw [he s hs,Nat.cast_zero,zero_mul])]
    simp [bill]
  | cons a r ih =>
    simp only [bill,List.map_cons,List.sum_cons]
    by_cases ha : ∃ s ∈ S,(asPoint s,w s)=a
    · obtain ⟨s,hs,rfl⟩ := ha
      rw [←add_sum_erase _ _ hs,restored]
      refine add_le_add le_rfl (ih _ ?_)
      intro t ht hw
      obtain ⟨hn,ht⟩ := mem_erase.mp ht
      rcases List.mem_cons.mp (h t ht hw) with he|he
      · exact False.elim (hn (congrArg (fun z : WarmCore.Intake.Light.Lag.Point × ℕ => marked z.1) he))
      exact he
    refine le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (hf _)) (ih _ ?_)
    intro t ht hw
    exact (List.mem_cons.mp (h t ht hw)).resolve_left (fun e => ha ⟨t,ht,e⟩)

theorem enumerated (T : Frames i) (f : Marked → ℚ) (hf : ∀ s,0 ≤ f s) :
    ∑ s ∈ live T,keptMass T s * f s ≤
      ∑ a,RoundedRates.weight i a / ((2^192:ℕ):ℚ) * bill (WarmCore.Intake.Light.Lag.records (i.val+1) (T a).values) f := by
  simp only [keptMass,sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  have h : ∀ s ∈ live T,0 < Inverse.weight (T a).values s →
      (asPoint s,Inverse.weight (T a).values s) ∈ WarmCore.Intake.Light.Lag.records (i.val+1) (T a).values :=
    fun s hs => recorded _ _ s ((memUniverse s _).mp (mem_filter.mp hs).1)
  have hnn := RoundedRates.weightNN i a
  apply le_trans _ (mul_le_mul_of_nonneg_left (billBound _ _ hf _ _ h)
    (div_nonneg hnn (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  exact le_of_eq (by ring)

def indexed (q : ℕ) (d : Fin 4) (count lim : ℕ) (m : Mask) (p : ℕ) (k : LagKey)
    (s : Marked) :=
  singletonTurn q 26 d (Send.midPrice Bulk.Capped.grid.m) s (count,lim,m,m) p k

theorem indexedNN (q : ℕ) (d : Fin 4) (count lim : ℕ) (m : Mask) (p : ℕ) (k : LagKey)
    (s : Marked) : 0 ≤ indexed q d count lim m p k s := by
  unfold indexed
  rw [←singletonEq]
  apply Send.Shared.collectNN
  intro e m v
  unfold Send.Sleep.support
  split
  · unfold Send.Sleep.constant
    positivity
  exact le_rfl

theorem foldedBill (T : Frames i) (d : Fin 4) (count lim : ℕ) (m : Mask) (p : ℕ) (k : LagKey) :
    foldedWeight T d count lim m p k ≤
      ∑ a,RoundedRates.weight i a / ((2^192:ℕ):ℚ) * bill (WarmCore.Intake.Light.Lag.records (i.val+1) (T a).values)
        (indexed (i.val+1) d count lim m p k) :=
  enumerated T _ (indexedNN _ _ _ _ _ _ _)

#print axioms foldedBill
