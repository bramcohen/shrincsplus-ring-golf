import Uniform2754ChainRadiusProofJointStays22
import Uniform2754ChainRadiusProofJointLaneRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Bands.Cohorts.ChainRim
open _root_.Uniform2754.Small.Packed
open MenuDP
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1200000

theorem onlyColdAt (b : ℕ) (Y : ℕ → ℕ → Channel) (i : ℕ) :
    coldWeights b 0 (hotGroups freq22) (quietGroups freq22) Y i =
    ∑ p ∈ range (min 25 b+1), ∑ D ∈ range (b-p+1), if 29*D+p=i then Y p 0 true D 0 else 0 := by
  unfold coldWeights coldPiece
  refine sum_congr rfl fun p hp => ?_
  have h : p ≤ b := by rw [mem_range] at hp;omega
  have age : admissibleAges b 0 p = {0} := by
    ext t
    simp [admissibleAges];omega
  rw [age,sum_singleton]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [loneHot,loneQuiet,ite_mul]
  intro k _ hk
  simp [loneHot,loneQuiet,hk]

theorem entryAt (b : ℕ) (Y : ℕ → ℕ → Channel) (i : ℕ) :
    coldWeights b 0 (hotGroups freq22) (quietGroups freq22) Y i =
    if i%29 ≤ min 25 b ∧ i/29 ≤ b-i%29 then Y (i%29) 0 true (i/29) 0 else 0 := by
  rw [onlyColdAt]
  split
  · rename_i ok
    rw [sum_eq_single_of_mem (i%29) (by simp;omega)]
    · rw [sum_eq_single_of_mem (i/29) (mem_range.mpr (by omega)),if_pos (by omega)]
      intro D _ ne; rw [if_neg (by omega)]
    intro p hp ne
    rw [mem_range] at hp
    exact sum_eq_zero fun D _ => if_neg (by omega)
  rename_i no
  refine sum_eq_zero fun p hp => sum_eq_zero fun D hD => ?_
  rw [mem_range] at hp hD
  exact if_neg (by omega)


def packedLane (n b s p D : ℕ) (d : Fin 4) (l : Mask) (m : Fin 16) (x : ℕ) :=
  basisPack (n-s-b) D (b-p-D)
    (laneTickets n b s p D d l (Bands.Cohorts.ChainRim.masked m)) (packedRank s p m) x

def laneCertificate (n b s : ℕ) (d : Fin 4) (l : Mask) (w : ℕ → ℕ) (B : ℕ) :=
  ∀ p ≤ min 25 b, ∀ D ≤ b-p,
    (∀ m : Fin 16, packedLane n b s p D d l m 1 < B) ∧
    (∑ m : Fin 16, 2048^(3*n)*D.factorial *
      limb B (packedLane n b s p D d l m B) (n-(s+p))) * 2^320 ≤
      w (29*D+p) * common (2^500) n

theorem coldAt {w : Window} {E L b s : ℕ} {freq : Code → ℕ} {l : Mask}
    (ok : Possible n d w E L freq) (lo : 3 ≤ n) (hi : n ≤ 28)
    (hl : l ∈ Bands.first d) (lim : s+b ≤ n)
    (eb : mass freq (fun _ => 1) = b) (ea : mass freq (fun c => c.2.2.2) = 0)
    (W : ℕ → ℕ) (R : ℕ) (r : 0 < R) (safe : (∑ i ∈ range (29*b+1), W i)*2^128 ≤ R)
    (pay : ∀ p ≤ min 25 b, ∀ D ≤ b-p, directTable (2^500) n d l s b 0 p 0 true D 0 * 2^320 ≤
      W (29*D+p) * common (2^500) n) :
    histTotal n 16 d l freq s 0 ≤ (readPrice b W freq R : ℚ) / ((2^320 : ℕ):ℚ) := by
  let M := tableDefault n d l s 0 b 0
  have small := eb.le.trans (show b ≤ 28 by omega)
  rw [shareTable ok hi 16 l s 0 b 0 eb ea lim M]
  have h : freq (2,1,2,1) = 0 ∧ freq (4,1,4,1) = 0 ∧ freq (8,0,8,1) = 0 := by
    simp [mass,ten] at ea
    omega
  have h1 : hotGroups freq = hotGroups freq22 := by
    simp only [hotGroups,hotCodes,List.map_cons,List.map_nil,groupOf,h.1,h.2.1,h.2.2]
    rfl
  have h2 : quietGroups freq = quietGroups freq22 := by
    simp only [quietGroups,h.1,h.2.1,h.2.2]
    rfl
  refine transfer b 0 freq small _ _ _ (by positivity) r W safe ?_
  intro i _
  refine (mul_le_mul_of_nonneg_right
    (numericUpper (unit:=2^500) (by positivity) lo hi hl 16 s b 0
      lim (by omega) _ small M i) (Nat.cast_nonneg _)).trans ?_
  rw [h1,h2,entryAt]
  split
  · rename_i bounded
    have hpos : 0 < (common (2^500) n : ℚ) := by
      unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
      positivity
    have hh := pay (i%29) bounded.1 (i/29) bounded.2
    rw [show 29*(i/29)+i%29=i by clear * - i; omega] at hh
    rw [numericTable,div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact_mod_cast hh
  simp

theorem certifiedCold {w : Window} {E L b s : ℕ} {freq : Code → ℕ} {l : Mask}
    (ok : Possible n d w E L freq) (lo : 3 ≤ n) (hi : n ≤ 28)
    (hl : l ∈ Bands.first d) (lim : s+b ≤ n)
    (eb : mass freq (fun _ => 1) = b) (ea : mass freq (fun c => c.2.2.2) = 0)
    (W : ℕ → ℕ) (R B : ℕ) (r : 0 < R) (safe : (∑ i ∈ range (29*b+1), W i)*2^128 ≤ R)
    (cert : laneCertificate n b s d l W B) :
    histTotal n 16 d l freq s 0 ≤ (readPrice b W freq R : ℚ) / ((2^320 : ℕ):ℚ) := by
  refine coldAt ok lo hi hl lim eb ea W R r safe ?_
  intro p hp D hd
  have add : p+D ≤ b := by omega
  rw [collapseCore lim add,←Equiv.sum_comp slotEquiv]
  have hc := cert p hp D hd
  exact (Nat.mul_le_mul_right _ (sum_le_sum fun m _ =>
    rowUpper lim add hi d l m B (hc.1 m))).trans hc.2
#print axioms certifiedCold
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
