import Uniform2754ChainRadiusProofJointShiftNormalize
import Uniform2754ChainRadiusProofJointShiftLane
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric



def bill (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (n s : ℕ) (h : Bool) (t : Fin 4) :=
  ∑ e ∈ range (n+1), M (lane q n e) * modeWord u b w.k (fun a => if a then n-e else e) i j s h t

def foldedCost (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
     ∑ s ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4, bill u b q w i j M n s h t *
       F h true (Paired.Duty.fullStep w q (w.k+n) s (if s=w.k+n then 0 else t.val))
  else 0

theorem foldLane (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel)
    (n : ℕ) (hn : n ≤ q) :
    (∑ e ∈ range (n+1), M (lane q n e) * normalized u b q w i j F (lane q n e)) =
      foldedCost u b q w i j M F n := by
  unfold foldedCost
  split
  · next ok =>

    let K (s : ℕ) (h : Bool) (t : Fin 4) :=
       F h true (Paired.Duty.fullStep w q (w.k+n) s (if s=w.k+n then 0 else t.val))
    let V (e s : ℕ) (h : Bool) (t : Fin 4) :=
       modeWord u b w.k (fun a => if a then n-e else e) i j s h t
    let L := (den u b)^(q-n) * (16*radix b)^(q-(w.k+n))
    trans ∑ e ∈ range (n+1), L * (∑ s ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4,
        M (lane q n e) * V e s h t * K s h t)
    · refine sum_congr rfl fun e he => ?_
      have he' : e ≤ n := Nat.le_of_lt_succ (mem_range.mp he)
      obtain ⟨hm,hd⟩ := laneParts hn he'
      have hp : populationSize w.k (fun a => if a then n-e else e) = w.k+n := by
        simp [populationSize]; omega
      have lt : w.k+w.x+e+(n-e) ≤ q := by omega
      simp only [normalized,hm,hd,hp,if_pos lt,show e+(n-e)=n by omega,
        show w.k+e+(n-e)=w.k+n by omega,L,V,K,mul_sum]
      refine sum_congr rfl fun s _ => sum_congr rfl fun h _ => sum_congr rfl fun t _ => ?_
      ac_rfl
    rw [← mul_sum]
    refine congrArg (L * ·) ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    simp only [bill,sum_mul,V,K]
  · next bad =>
    refine sum_eq_zero fun e he => ?_
    have he' : e ≤ n := Nat.le_of_lt_succ (mem_range.mp he)
    obtain ⟨hm,hd⟩ := laneParts hn he'
    simp only [normalized,hm,hd,Nat.add_assoc,Nat.add_sub_of_le he']
    rw [if_neg (by omega), mul_zero]


theorem foldAll (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel) :
    (∑ r ∈ range ((q+1)^2), M r * normalized u b q w i j F r) =
      ∑ n ∈ range (q+1), foldedCost u b q w i j M F n := by
  rw [laneTotal]
  · exact sum_congr rfl fun n hn => foldLane u b q w i j M F n (Nat.le_of_lt_succ (mem_range.mp hn))
  · intro r hr
    unfold normalized
    dsimp only
    rw [if_neg (by omega),mul_zero]

theorem foldedRates (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (hb : b.val ≠ 7) (I : Finset Marked) (v : Marked → ℕ) :
    let u := Event.width i
    let F := rollFee u q (continuationFee R i q d) (7-(b.val+1))
    (∑ s ∈ I,v s * deckFee R i q d b s) =
      ∑ y ∈ I.image young, ∑ n ∈ range (q+1),
        foldedCost u b.val q (Paired.Duty.start y) false false (groupedWord u b.val q I v y) F n := by
  simp only [normalRates R i q d b hb,foldAll]
#print axioms foldedRates
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
