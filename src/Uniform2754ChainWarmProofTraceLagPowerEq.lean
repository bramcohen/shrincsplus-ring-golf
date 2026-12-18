import Uniform2754ChainWarmProofTraceLagPower
import Uniform2754ChainWarmProofTraceLagTwist
import Uniform2754ChainWarmProofTraceLagRoute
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
open Send.Shared
open WarmCore.Intake.Light
open Assignment

theorem twistPair (U V : List Packet) (N r x y : ℕ) (hu : size U = r)
    (hv : size V = N-r) (hr : r ≤ N) :
    twist U x y * twist V x 1 =
      ∑ l ∈ range (N+1), ∑ p ∈ range (N+1),
        (if l ≤ r then ageCoeff U V p (r-l) else 0) * (x^p*y^l) := by
  rw [twistEq,twistEq,hu,hv]
  rw [sum_mul]
  simp only [one_pow,mul_one,mul_sum]
  symm
  rw [←sum_subset (show range (r+1) ⊆ range (N+1) from range_mono (by omega))]
  · refine sum_bij' (fun l _ => r-l) (fun i _ => r-i) ?_ ?_ ?_ ?_ ?_
    · intro l _;rw [mem_range];omega
    · intro i _;rw [mem_range];omega
    · intro l hl;rw [mem_range] at hl;omega
    · intro i hi;rw [mem_range] at hi;omega
    intro l hl
    rw [mem_range] at hl
    let A := (range (N+1)).filter fun p => r-l ≤ p ∧ p-(r-l) ≤ N-r
    rw [←sum_subset (show A ⊆ range (N+1) from filter_subset _ _)]
    · refine sum_bij' (fun p _ => p-(r-l)) (fun j _ => j+(r-l)) ?_ ?_ ?_ ?_ ?_
      · intro p hp;exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2.2)
      · intro j hj;simp only [A,mem_filter,mem_range] at hj ⊢;omega
      · intro p hp;simp only [A,mem_filter,mem_range] at hp;omega
      · intro j _;omega
      intro p hp
      obtain ⟨_,ha⟩ := mem_filter.mp hp
      rw [if_pos (by omega : l ≤ r),ageCoeff,hv,if_pos ha]
      have he : r-(r-l) = l := by omega
      have hx : x^p = x^(r-l)*x^(p-(r-l)) := by rw [←pow_add,Nat.add_sub_of_le ha.1]
      rw [he,hx]
      ring
    intro p hp hn
    simp only [A,mem_filter,hp,true_and] at hn
    rw [if_pos (by omega : l ≤ r),ageCoeff,hv,if_neg hn,zero_mul]
  intro l _ hn
  rw [mem_range] at hn
  simp [show ¬l ≤ r by omega]

theorem fingerprintEq (N r A o D x y : ℕ) (ha : A≤r) (hr : r≤N)
    (ho : o≤N-r) (hd : D≤o) :
    Lag.fingerprint x y N r A o D = Lag.expanded x y N r A o D := by
  have hu : size (recent r A) = r := by
    simp only [size,recent,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have hv : size (distant N r o D) = N-r := by
    simp only [size,distant,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  simp only [Lag.expanded,accumulated,agingEq]
  rw [←twistPair _ _ _ _ _ _ hu hv hr]
  simp only [Lag.fingerprint,recent,distant,twist,mul_one,one_mul]
  ring

#print axioms fingerprintEq
