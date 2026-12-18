import Uniform2754ChainRadiusProofJointCaps22
import Uniform2754ChainRadiusProofJointEligible22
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
open _root_.RadiusMini.R22Grid
set_option exponentiation.threshold 320000
set_option maxHeartbeats 7000000

theorem boundedRead22 {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq) (eb : mass freq (fun _ => 1) = 8)
    (ea : mass freq (fun c => c.2.2.2) = 0) :
    readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix ≤
      _root_.RadiusMini.R22Grid.top (tierSize freq 2) (tierSize freq 3) := by
  have h0 : tierSize freq 1 = 0 := by rw [←ea];simp [tierSize,mass,ten,tier]
  have bit (v : ℕ) (hv : v ≤ 1) : ∃ b : Bool, v = b.toNat := by
    cases v with
    | zero => exact ⟨false,rfl⟩
    | succ v => have : v=0 := by omega
                subst v
                exact ⟨true,rfl⟩
  obtain ⟨a,ha⟩ := bit _ (ok.marks (4,0,4,0) (by decide) (by decide) (by decide) (by decide)).1
  obtain ⟨b,hb⟩ := bit _ (ok.marks (8,0,8,0) (by decide) (by decide) (by decide) (by decide)).1
  obtain ⟨c,hc⟩ := bit _ (ok.marks (1,0,4,0) (by decide) (by decide) (by decide) (by decide)).1
  obtain ⟨d,hd⟩ := bit _ (ok.marks (1,0,8,0) (by decide) (by decide) (by decide) (by decide)).1
  obtain ⟨s,_,ty,tz⟩ := sizes freq
  have main : freq (1,0,1,0) = 8 - tierSize freq 2 - tierSize freq 3 := by omega
  have one : freq (1,0,2,0) = tierSize freq 3 - c.toNat - d.toNat := by omega
  have two : freq (2,0,2,0) = tierSize freq 2 - a.toNat - b.toNat := by omega
  have e : reverseTable 232 _root_.RadiusMini.R22Grid.weight _root_.RadiusMini.R22Grid.radix = rev :=
    listSums _ _
  unfold readPrice
  rw [show 29*8 = (232:ℕ) by decide,e]
  simp only [coldGroups,coldCodes,List.map_cons,List.map_nil,groupOf,ha,hb,hc,hd,main,one,two]
  exact _root_.RadiusMini.R22Grid.band ⟨tierSize freq 2,by omega⟩ ⟨tierSize freq 3,by omega⟩
    (show tierSize freq 2+tierSize freq 3≤8 by omega) a b c d
    (show a.toNat + b.toNat ≤ tierSize freq 2 by omega)
    (show c.toNat + d.toNat ≤ tierSize freq 3 by omega)
#print axioms boundedRead22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
