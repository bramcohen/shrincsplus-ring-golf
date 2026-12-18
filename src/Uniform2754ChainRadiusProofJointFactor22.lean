import Uniform2754ChainRadiusProofJointScale22
import Uniform2754ChainRadiusProofJointPay22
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
open _root_.RadiusMini.Trial
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

abbrev TripleNat := Σ _ : ℕ, Σ _ : ℕ, ℕ

def oldT (D : ℕ) : Finset TripleNat :=
  (range (D+1)).sigma fun x => (range (x+1)).sigma fun h => range (h+1)

def newT (D : ℕ) : Finset TripleNat :=
  (range (D+1)).sigma fun y => (range (y+1)).sigma fun _ => range (D-y+1)

theorem diagonal22 (D : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ x ∈ range (D+1), ∑ h ∈ range (x+1), ∑ r ∈ range (h+1), f x h r) =
    ∑ y ∈ range (D+1), ∑ z ∈ range (y+1), ∑ r ∈ range (D-y+1), f (y+r) (z+r) r := by
  have eq : (∑ u ∈ oldT D, f u.1 u.2.1 u.2.2) =
      ∑ u ∈ newT D, f (u.1+u.2.2) (u.2.1+u.2.2) u.2.2 := by
    refine sum_bij' (fun u _ => ⟨u.1-u.2.2,u.2.1-u.2.2,u.2.2⟩)
      (fun u _ => ⟨u.1+u.2.2,u.2.1+u.2.2,u.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x,h,r⟩ hh; simp [oldT,newT] at hh ⊢;omega
    · rintro ⟨x,h,r⟩ hh; simp [oldT,newT] at hh ⊢;omega
    · rintro ⟨x,h,r⟩ hh
      simp [oldT] at hh
      simp [Nat.sub_add_cancel (show r≤x by omega),Nat.sub_add_cancel (show r≤h by omega)]
    · rintro ⟨x,h,r⟩ hh;simp
    · rintro ⟨x,h,r⟩ hh
      simp [oldT] at hh
      simp [Nat.sub_add_cancel (show r≤x by omega),Nat.sub_add_cancel (show r≤h by omega)]
  simpa only [oldT,newT,sum_sigma] using eq

#print axioms diagonal22
end Joint
namespace Joint
open _root_.RadiusMini.Trial
set_option maxHeartbeats 7000000

theorem foldedEq (m : Fin 16) (p D j a : ℕ) (hd : D≤8) (ha : a≤6) :
    _root_.RadiusMini.Trial.ticket m p D j a = _root_.RadiusMini.Trial.folded m p D j a := by
  simp only [_root_.RadiusMini.Trial.ticket,_root_.RadiusMini.Trial.folded,_root_.RadiusMini.Trial.frontSum,_root_.RadiusMini.Trial.add,←listSums,viaEq]
  rw [diagonal22]
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  rw [mem_range] at hy hz
  split
  · rename_i h
    simp only [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have E : D-(y+r)+a+r = D-y+a := by omega
    have ex : 44-(y+r+(D-y+a)) = D-y-r + (44-(D+(D-y+a))) := by omega
    simp only [E,Nat.add_sub_cancel,if_pos h,ex,pow_add]
    ring
  rename_i h
  exact sum_eq_zero fun r hr => by
    rw [mem_range] at hr
    have E : D-(y+r)+a+r = D-y+a := by omega
    simp only [E,Nat.add_sub_cancel,if_neg h]

theorem reduced (p D : ℕ) (hd : D ≤ 8) :
    _root_.RadiusMini.Trial.ok p D = okG p D := by
  have he : _root_.RadiusMini.Trial.row p D = rowG p D := by
    funext m
    simp only [_root_.RadiusMini.Trial.row,rowG,_root_.RadiusMini.Trial.add,←listSums]
    refine sum_congr rfl fun a ha => sum_congr rfl fun j _ => ?_
    rw [mem_range] at ha
    rw [foldedEq m p D j a hd (by omega)]
    rfl
  simp only [_root_.RadiusMini.Trial.ok,okG,_root_.RadiusMini.Trial.total,totalG,he]

#print axioms reduced
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
