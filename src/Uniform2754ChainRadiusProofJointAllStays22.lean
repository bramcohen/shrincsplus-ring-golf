import Uniform2754ChainRadiusProofJointStays22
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
open Paired.Duty

def allAt22 (W : ℕ → ℕ → ℕ) (freq : Code → ℕ) : Stack :=
  fun m _ s => if s ≤ 14 then multiplier m * (rawAt22 W freq s / 1000000) else 0

theorem allSlot22 {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq) (eb : mass freq (fun _ => 1) = 8)
    (ea : mass freq (fun c => c.2.2.2) = 0) (c t s : ℕ) (m : Mask)
    (hm : m ∈ Paired.Duty.selected 0 false false)
    (W : ℕ → ℕ → ℕ) (fc : ∀ s ≤ 14, Forecast22 W s) :
    tightQuote 22 16 0 freq false c m t s ≤ allAt22 W freq m t s := by
  have hn : (Partial.due false 0 m).card = 0 := by rw [noDue22];rfl
  have hnz : 0 ≤ allAt22 W freq m t s := by unfold allAt22 rawAt22;split <;> positivity
  unfold tightQuote
  dsimp only
  split
  · rename_i yes
    have hs : s ≤ 14 := by clear * - yes eb hn;omega
    apply max_le hnz
    apply sup'_le
    intro j hj
    have eq : j=0 := by rw [mem_range,hn,Nat.zero_min] at hj;omega
    subst j
    rw [hn,allAt22,if_pos hs,←mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℚ)<1000000),
      rawAt22,←mul_div_assoc,mul_comm (multiplier m:ℚ)]
    exact arbitraryStay22 ok eb ea s hs W (fc s hs) (eligible22 m hm)
  exact hnz

variable {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}

theorem allPanel22 [Fact _root_.Uniform2754.WarmReplay] (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8)
    (ea : mass (pickFrequency 0 g p) (fun c => c.2.2.2) = 0)
    (W : ℕ → ℕ → ℕ) (fc : ∀ s ≤ 14, Forecast22 W s) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      billEnd 16 w.k (Paired.load p) 0 false false (allAt22 W (pickFrequency 0 g p)) := by
  apply radiusStackBound (i:=0) (by decide) h hp
  intro m hm
  have step := fun a s => allSlot22 (possible h hp 0) eb ea
    (Paired.load p false+Paired.load p true) a s m hm W fc
  obtain ⟨nn,le⟩ := tightReceipt (i:=0) (p:=p) (d:=0) (incoming:=false)
    (first:=false) h.fit.ready m hm
  constructor
  · exact fun z s => (nn z s).trans (step z s)
  intro x l z y eq low
  exact (le x z y eq low).trans (step _ _)
#print axioms allPanel22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
