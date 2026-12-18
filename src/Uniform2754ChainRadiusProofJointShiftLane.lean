import Uniform2754ChainRadiusProofJointShiftAge
import Uniform2754ChainRadiusProofJointShiftTags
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



def lane (q n e : ℕ) := e+(q+1)*(n-e)

theorem laneParts {q n e : ℕ} (hn : n ≤ q) (he : e ≤ n) :
    lane q n e % (q+1) = e ∧ lane q n e / (q+1) = n-e := by
  have h : e < q+1 := by omega
  simp [lane,Nat.add_mul_div_left,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

theorem laneTotal (q : ℕ) (G : ℕ → ℕ)
    (h : ∀ r, q < r%(q+1)+r/(q+1) → G r = 0) :
    (∑ r ∈ range ((q+1)^2), G r) =
      ∑ n ∈ range (q+1), ∑ e ∈ range (n+1), G (lane q n e) := by
  let I := (range ((q+1)^2)).filter (fun r => r%(q+1)+r/(q+1) ≤ q)
  let J := (range (q+1)).sigma (fun n => range (n+1))
  have H : ∑ r ∈ I, G r = ∑ r ∈ range ((q+1)^2), G r := by
    refine sum_subset (filter_subset _ _) ?_
    intro r hr hi
    exact h r (lt_of_not_ge (fun hn => hi (mem_filter.mpr ⟨hr,hn⟩)))
  rw [←H]
  symm
  trans ∑ p ∈ J, G (lane q p.1 p.2)
  · simp only [J,sum_sigma]
  refine sum_bij' (fun p _ => lane q p.1 p.2)
    (fun r _ => ⟨r%(q+1)+r/(q+1),r%(q+1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,e⟩ hp
    simp [J] at hp
    obtain ⟨hm,hd⟩ := laneParts (q:=q) (n:=n) (e:=e) (by omega) (by omega)
    simp only [I,mem_filter,mem_range,pow_two,← Nat.div_lt_iff_lt_mul (Nat.succ_pos q),hm,hd]
    omega
  · intro r hr
    simp [I] at hr
    simp [J]; omega
  · rintro ⟨n,e⟩ hp
    simp [J] at hp
    obtain ⟨hm,hd⟩ := laneParts (q:=q) (n:=n) (e:=e) (by omega) (by omega)
    simp [hm,hd];omega
  · intro r _
    simp [lane,Nat.mod_add_div]
  · intros;rfl

#print axioms laneTotal
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
