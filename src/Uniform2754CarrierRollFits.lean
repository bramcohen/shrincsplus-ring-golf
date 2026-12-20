import Uniform2754CarrierProjection
import Uniform2754CarrierEarlyBound
import Uniform2754CarrierFifthLabels

/-! Connect the sparse and grouped projection bounds to the actual
rolled supply table. Its terminal support is fixed by the end tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Rolling _root_.Uniform2754.CarrierEarly
namespace Coins.Account.CarrierProjection
open CarrierRolled
noncomputable section
set_option maxHeartbeats 2200000

theorem rolled_support (L : ℕ → Rolling.Step) (last : (L 32).last = true) (d : ℕ) :
    Rolling.Early.Support d (rolled L d) := by
  have first : ∀ z, rolled L 32 z ≠ 0 → ∃ i a b, z = Census.mk i a b 0 0 := by
    rw [rolledStep L (by decide : 32 < 36),show 32+4=36 by decide,rolledEnd]
    refine Rolling.Early.first _ _ last ?_
    intro p _ live
    refine ⟨p.centers,p.b,?_⟩
    by_contra miss
    exact live (by simp [endTable,miss])
  constructor
  · rintro rfl
    exact first
  · rintro rfl
    rw [rolledStep L (by decide : 28 < 36)]
    exact Rolling.Early.second _ _ (fun z _ => first z)

theorem early_fits (L : ℕ → Rolling.Step) (last : (L 32).last = true)
    (d H : ℕ) (cs nums : List ℕ) (len : nums.length = H+1)
    (mass : Rolling.Early.Caps d H (rolled L d) cs)
    (cost : ∀ q < H+1, subtotal cs q ≤ (nums[q]?.getD 0 : ℚ) / 2^107) :
    Fits L d nums := by
  intro q hq
  rw [len] at hq
  exact Rolling.Early.bound d H cs nums _ (slice q) q (rolled_support L last d) mass
    (Nat.le_of_lt_succ hq) (fun _ => mem_slice) (cost q hq)

theorem final_fits {n : ℕ} (L : ℕ → Rolling.Step) (ls : List (Fifth.Label n))
    (nums : List ℕ) (len : nums.length = n) (checked : Fifth.Project ls nums)
    (inp : ∀ l ∈ ls, l.segment.Incoming (rolled L 20))
    (pay : ∀ l ∈ ls, l.segment.Covered (L 16) (rolled L 20)) :
    Fits L 16 nums := by
  intro q hq
  rw [len] at hq
  rw [rolledStep L (by decide : 16 < 36)]
  exact checked (L 16) (rolled L 20) (slice q) q hq (fun _ => mem_slice)
    (rolledGood L 20) inp pay

#print axioms early_fits
#print axioms final_fits
end
end Coins.Account.CarrierProjection
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
