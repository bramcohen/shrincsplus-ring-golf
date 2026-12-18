import Uniform2754ChainRadiusProofJointHighProof22
import Uniform2754ChainRadiusProofJointHighScaleProof22
import Uniform2754ChainRadiusProofJointMixedFlow22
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
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight
set_option maxHeartbeats 490000
set_option maxRecDepth 34000
set_option exponentiation.threshold 1500000


def dScale (D : ℕ) (m : Mask) := WarmMini.Neck22.byDegree D (slotPosition m)

theorem degreeGroup (b lim : ℕ) (v : Mask) (D j a : ℕ) (hd : D ≤ 22) :
    integerGroup 22 0 b lim m v D j a * 1000000 ≤
      integerGroup 22 0 b lim {0} v D j a * dScale D m := by
  rw [Long.anyCount 22 b 8 lim m,Long.anyCount 22 b 8 lim {0}]
  have hh (big : Bool) (x h : ℕ) (hx : x ≤ D) (hh : h ≤ x) :
      initialRows 22 0 14 m big x 0 h * 1000000 ≤
        initialRows 22 0 14 {0} big x 0 h * dScale D m :=
    (allCostLe22 m big (slotPosition m) (placeSlot m) x h (by omega) hh).trans
      (Nat.mul_le_mul_left _ (WarmMini.Neck22.increase ⟨x,by omega⟩ ⟨D,by omega⟩ hx (slotPosition m)))
  simp only [integerGroup,sparseCell,loopEq,sum_mul]
  refine sum_le_sum fun B _ => sum_le_sum fun r _ => sum_le_sum fun x _ =>
    sum_le_sum fun h hx => ?_
  rw [mem_range] at hx
  split
  · unfold raiseTicket
    rw [mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m),mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m),mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (hh B.high x h (by omega) (by omega))))
  simp

theorem degreeRatio22 (unit b s p D A t k : ℕ) (bit : Bool) (hd : D ≤ 22) :
    directTable unit 22 0 m s b A p t bit D k * 1000000 ≤
      directTable unit 22 0 {0} s b A p t bit D k * (dScale D m) := by
  simp only [directTable,sum_mul]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  simp only [directRow,sum_mul]
  refine sum_le_sum fun a _ => sum_le_sum fun k _ => ?_
  unfold dotDigit
  rw [mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m),mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m),mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (degreeGroup _ _ _ _ _ _ hd)))



abbrev FullGrid := ℕ → MixedGrid
def DegreePaid (W : FullGrid) := ∀ b ≤ 22, ∀ s, s+b ≤ 22 → ∀ p ≤ b, ∀ D, 2 ≤ D → D ≤ b-p →
  ∀ y ≤ p, ∀ γ ≤ b-p-D, _root_.RadiusMini.High.verified b s p D y γ (W b s p D y γ)

def degreePrice (W : FullGrid) (m : Mask) (b s A p t : ℕ) : Channel :=
  fun bit D k =>
    if D ≤ 1 then 0 else
      ((W b s p D (if bit then t else t-1) (A-t-k) * dScale D m : ℕ):ℚ) /
        (((1000000:ℕ) * 2^320:ℕ):ℚ)

theorem degreeRow {b s A p t D k : ℕ} (bit : Bool)
    (lim : s+b ≤ 22) (hp : p ≤ b) (ht : t ≤ p) (hd : D ≤ b-p) (hk : k ≤ D)
    (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ b)
    {W : FullGrid} (paid : DegreePaid W) :
    numericTable (2^500) 22 0 m s b A p t bit D k ≤ degreePrice W m b s A p t bit D k := by
  simp only [numericTable,degreePrice]
  split
  · rename_i h
    have a := degreeRatio22 (m:=m) (2^500) b s p D A t k bit (by omega)
    have z : directTable (2^500) 22 0 {0} s b A p t bit D k = 0 := by
      simp only [directTable,directRow,dotDigit,Long.anyCount 22 b 8,emptyGroup22 _ _ h,zero_mul,sum_const_zero,mul_zero]
    rw [z,zero_mul] at a
    have e : directTable (2^500) 22 0 m s b A p t bit D k = 0 := by omega
    rw [e,Nat.cast_zero,zero_div] <;> exact le_rfl
  rename_i h
  have hpos : 0 < (common (2^500) 22 : ℚ) := by
    unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
    positivity
  exact applyRatio (degreeRatio22 (m:=m) (2^500) b s p D A t k bit (by omega))
    (Long.globalAt b s p D A t k (W b s p D (if bit then t else t-1) (A-t-k)) bit lim ht hk hot cold
      (paid b (by omega) s lim p (by omega) D (by omega) hd (if bit then t else t-1) (by split <;> omega)
        (A-t-k) (by omega))) hpos

def degreeQuote (W : FullGrid) (freq : Code → ℕ) : Stack :=
  let b := mass freq (fun _ => 1)
  fun m _ s => if s+b ≤ 22 then max 0 (lookup b (mass freq (fun c => c.2.2.2)) freq
    (degreePrice W m b s (mass freq (fun c => c.2.2.2)))) else 0

theorem fullProfile {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq)
    {W : FullGrid} (paid : DegreePaid W) :
    ValidCell 22 16 0 false false (E+L) freq (degreeQuote W freq) := by
  intro m hm t s
  constructor
  · unfold degreeQuote
    split
    · exact le_max_left ..
    exact le_rfl
  intro μ offer
  have hn : (Partial.due false 0 m).card = 0 := by rw [noDue22];rfl
  let b := mass freq (fun _ => 1)
  have eb : mass freq (fun _ => 1) = b := rfl
  simp only [offeredAt,hn] at offer
  have hs : s+b ≤ 22 := by omega
  have e : μ=0 := by omega
  subst μ
  let A := mass freq (fun c => c.2.2.2)
  have ha : A ≤ b := by
    have h : A = tierSize freq 1 := by simp [A,mass,tierSize,ten,tier]
    have := sizes freq
    omega
  let M := tableDefault 22 0 m s 0 b A
  simp only [degreeQuote,show s + mass freq (fun _ => 1) ≤ 22 from hs,if_true]
  rw [shareTable ok (by decide) 16 m s 0 b A eb rfl (by omega) M]
  refine le_max_of_le_right (reachableLookup (A:=A) freq (by omega) eb rfl ?_)
  intro p hp t ht bit D hd k hk hot cold
  exact (oneDirect (n:=22) (d:=0) (u:=16) (m:=m) (b:=b) (s:=s) (p:=p) (t:=t) (bit:=bit) (D:=D) (k:=k) (by decide) (by decide) (eligible22 m hm) (by omega) ha hp ht hd M).trans
    (degreeRow bit hs hp ht hd hk hot cold paid)
#print axioms fullProfile
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
