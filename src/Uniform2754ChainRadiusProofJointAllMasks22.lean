import Uniform2754ChainRadiusProofJointTwist22
import Uniform2754ChainRadiusProofJointNeck22Proof
import Uniform2754ChainRadiusProofJointCovers22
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
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Join MenuDP.BatchMenu.Scalar.Direct
open WarmMini.Neck22
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 150000

theorem braidOk22 (L B : ℕ) (big : Bool) (l : List (Fin 4)) (h : ∀ i ∈ l,i ≠ 0)
    (n : ℕ) (hn : n ≤ 8) :
    Join.roll (fun i => (Neck22.earlyCard L big i,Neck22.earlyCard L big i)) l n B =
      braid B l n := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    rw [Join.roll,braid]
    apply Twist22.twistEq
    · exact fun j hj => ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) j (hj.trans hn)
    exact fun j hj => Neck22.exactCard L B big i (h i (by simp)) j (hj.trans hn)

theorem costOk22 (L B c : ℕ) (m : Mask) (big : Bool) (k : Fin 8)
    (e : earlySlots m 0 [0,1,2,3] = positions k) (n : ℕ) (hn : n ≤ 8) :
    BatchMenu.front L 22 0 c m big n B = WarmMini.Neck22.cost B (positions k) n := by
  rw [Join.frontEq,frontLayer,e,Join.rolled _ _ _ _ _ (Join.initial L 22 big)]
  apply Twist22.twistEq
  · have h : ∀ k : Fin 8, ∀ i : Fin 4,i ∈ positions k → i ≠ 0 := by decide +kernel
    exact fun j hj => braidOk22 L B big _ (h k) j (hj.trans hn)
  exact fun j hj => Twist22.frontBasic L B j c big (hj.trans hn)

theorem place22 : ∀ m : Mask, ∃ k : Fin 8, earlySlots m 0 [0,1,2,3] = positions k := by
  decide +kernel

theorem costLe22 (m : Mask) (big : Bool) (k : Fin 8)
    (e : earlySlots m 0 [0,1,2,3] = positions k) (n j : ℕ) (hn : n ≤ 8) (hj : j ≤ n) :
    initialRows 22 0 14 m big n 0 j * 1000000 ≤
      initialRows 22 0 14 {0} big n 0 j * WarmMini.Neck22.scale k := by
  obtain ⟨a,b⟩ := Twist22.checked ⟨n,by omega⟩ k
  have fit : BatchMenu.front n 22 0 14 m big n 1 < BatchMenu.radix n := by
    rw [costOk22 _ _ _ _ _ _ e _ hn]
    exact a
  rw [frontRead _ _ _ _ _ _ _ hj fit,pull,costOk22 _ _ _ _ _ _ e _ hn,zero_mul,zero_add]
  have v := b ⟨j,by omega⟩ hj
  cases big
  · rw [Pilot22Small.allRows _ _ _ hn hj]; exact v
  rw [Pilot22Big.allRows _ _ _ hn hj]; exact v

theorem covered22 (m : Mask) : Covers22 m := by
  obtain ⟨k,e⟩ := place22 m
  have hs : ∀ k : Fin 8,WarmMini.Neck22.scale k ≤ 1000000 := by decide +kernel
  intro big x h hx hh
  exact Nat.le_of_mul_le_mul_right
    ((costLe22 m big k e x h hx hh).trans (Nat.mul_le_mul_left _ (hs k))) (by decide)

open Bands.Cohorts.ChainRim
theorem profileAllMasks22 {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0)
    (m : Mask) (hl : m ∈ Bands.first 0) :
    histTotal 22 16 0 m freq 8 0 ≤
      (readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix : ℚ) / ((2^320 : ℕ):ℚ) :=
  coldMask22 ok eb ea (covered22 m) hl (tableDefault 22 0 m 8 0 8 0)
    compressedRank22 Narrow.Carry.pilotRank (fromPayments payments22)

#print axioms profileAllMasks22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
