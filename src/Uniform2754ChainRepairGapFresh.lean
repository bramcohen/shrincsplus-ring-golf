import Uniform2754ChainRepairGapAge
import Uniform2754ChainRepairGapMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired
def tier (b c : ℕ) : Status → ℕ
  | .pending => 1
  | .centered => 2
  | .released a _ rad mark =>
    if b-a  ≤  2 ∧ premium rad mark=4 then 8
    else if b-a = 3 ∧ c=0 ∧ premium rad mark=4 then 4
    else if b-a  ≤  2 ∨ b-a=3 ∧ c<2 then 2 else 1

theorem tierRange (b c : ℕ) (s : Status) : 1  ≤  tier b c s ∧ tier b c s  ≤  8 := by
  cases s <;> simp only [tier] <;> (try split_ifs) <;> decide

theorem tierFee {a b c i rad : ℕ} {d : ℤ} {mark : Bool}
    (hi : i<4) (hc : c<4) (lt : a ≤ b) (ok : Available rad i mark)
    (ne : d≠0) (lo : -(rad:ℤ)  ≤  d) (up : d ≤ rad)
    (tag : premium rad mark ≠ 2) :
    GapReceipt.tagFee (4*b+c+1) (4*a+i+1) d  ≤ 
      prepaid rad mark * tier b c (.released a i rad mark) := by
  have bf : baseFee (4*b+c+1) (4*a+i+1) =
      if b-a ≤ 2 ∨ b-a=3 ∧ c<2 then 2 else 1 := by
    simp only [baseFee, Nat.add_sub_cancel, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    split_ifs <;> omega
  have ofe : outerFee (4*b+c+1) (4*a+i+1) =
      if b-a ≤ 2 then 8 else if b-a=3 ∧ c=0 then 4 else baseFee (4*b+c+1) (4*a+i+1) := by
    simp only [outerFee, Nat.add_sub_cancel, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    split_ifs <;> omega
  by_cases hh : premium rad mark=4
  · have h : mark=true ∧ rad=4 := by unfold premium at hh; split at hh <;> simp_all
    obtain ⟨rfl,rfl⟩ := h
    rw [GapReceipt.tagFee,ofe,bf,tier,prepaid,premium]
    by_cases e : d.natAbs≥2
    · rw [if_pos e]
      refine le_trans (min_le_right _ _) ?_
      split_ifs <;> omega
    rw [if_neg e,priorFee,if_pos (show d.natAbs=1 by omega)]
    split_ifs <;> omega
  have p : priorFee d  ≤  prepaid rad mark := by
    have := ok.1
    cases mark <;> simp only [priorFee,prepaid,premium,Bool.false_eq_true,if_false,if_true] at tag hh ⊢ <;> split_ifs <;> omega
  simp only [tier,hh,and_false,if_false,GapReceipt.tagFee,bf]
  split
  · exact le_trans (min_le_left _ _) (by rw [mul_comm];exact Nat.mul_le_mul_right _ p)
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ p
#print axioms tierFee
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

