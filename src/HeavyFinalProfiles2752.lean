import HeavyFinalLoss2752
import Uniform2754LatePrefixFold

/-! A terminal state contributes to at most two joint profiles even
after clipping the center count and high endpoint. -/
namespace Uniform2752.Heavy.Final
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

@[ext] structure Profile where
  center : ℕ
  recent : ℕ
  high : ℕ
  mid : ℕ
deriving DecidableEq

def fits (r : Row) (s : State) (p : Profile) : Prop :=
  p.center = min r.lanes s.center ∧ compatible r s p.recent p.high p.mid = true

def floorHigh (s : State) :=
  min s.count ((s.flags.testBit 3 || s.center != 0).toNat + (s.flags.testBit 2).toNat)

def slot (r : Row) (s : State) (p : Profile) :=
  if r.last % 4 = 0 then p.mid else p.high - floorHigh s

theorem bounds {r : Row} {s : State} {p : Profile} (h : fits r s p) :
    p.center = min r.lanes s.center ∧ p.recent = s.count ∧
    slot r s p < 2 ∧
    (if r.last % 4 = 0 then
      p.high = min s.count ((s.flags.testBit 3 || s.center != 0).toNat +
        (s.flags.testBit 2).toNat + (s.flags.testBit 1).toNat)
     else p.mid = 0 ∧ floorHigh s ≤ p.high) := by
  obtain ⟨hc,h⟩ := h
  by_cases b : r.last % 4 = 0
  · have e : r.last = r.block := by unfold Row.block; omega
    simp only [compatible, e.symm, beq_self_eq_true, if_true, b, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [slot, if_pos b]
    cases ht : s.flags.testBit 0 <;> simp [ht] at h <;> omega
  · have e : r.last ≠ r.block := by unfold Row.block; omega
    have stop : (r.last % 4 == 0 && s.flags.testBit 0).toNat = 0 := by simp [b]
    simp only [compatible, stop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      if_neg e, Nat.add_zero] at h
    obtain ⟨⟨⟨recent, lower⟩, upper⟩, mid⟩ := h
    rw [recent] at lower upper
    have zero : p.mid ≤ 0 := mid.trans (min_le_left _ _)
    have bit := Bool.toNat_le (s.flags.testBit 1)
    simp only [slot, if_neg b, floorHigh]
    exact ⟨hc, recent, by omega, by omega, lower⟩

theorem two (r : Row) (s : State) (grid : Finset Profile) :
    (grid.filter (fits r s)).card ≤ 2 := by
  rw [← card_range 2]
  refine card_le_card_of_injOn (slot r s) ?_ ?_
  · intro p hp
    exact mem_range.mpr (bounds (mem_filter.mp hp).2).2.2.1
  · intro p hp q hq eq
    obtain ⟨cp,rp,_,ap⟩ := bounds (mem_filter.mp hp).2
    obtain ⟨cq,rq,_,aq⟩ := bounds (mem_filter.mp hq).2
    apply Profile.ext (cp.trans cq.symm) (rp.trans rq.symm)
    · by_cases b : r.last % 4 = 0 <;> simp only [slot,b,if_true,if_false] at eq ap aq <;> omega
    · by_cases b : r.last % 4 = 0 <;> simp only [slot,b,if_true,if_false] at eq ap aq <;> omega

theorem width (r : Row) (s : State) (grid : Finset Profile) :
    (∑ p ∈ grid, if fits r s p then (1 : ℚ) else 0) ≤ 2 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast two r s grid

#print axioms bounds
#print axioms two
#print axioms width
end
end Uniform2752.Heavy.Final
