import Uniform2754ChainRepairGapLevySlots
import Uniform2754ChainRepairGapLevyClaims

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Plan
open Finset Forest _root_.Uniform2754.Levy
noncomputable section
set_option maxHeartbeats 3000000

theorem levy_card (n R t h : ℕ) (hn : n ≤ _root_.Uniform2754.Levy.count R h) :
    levy n R t h =
      ∑ k ∈ range (n+1), ((((slotsHere R h).powersetCard k).filter
        fun S => need n t h R ≤ ∑ z ∈ S, score h z).card : ℚ) * SheetMass.freshCount n k := by
  unfold levy subsequent
  rw [sum_filter,sum_powerset]
  rw [← sum_subset (range_mono (Nat.succ_le_succ (show n ≤ (slotsHere R h).card by
    rwa [slot_count]))) (fun k _ out => ?_)]
  · refine sum_congr rfl fun k _ => ?_
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_congr rfl fun S hs => ?_
    rw [(mem_powersetCard.mp hs).2]
    rfl
  · simp only [mem_range] at out
    refine sum_eq_zero fun S hs => ?_
    simp [(mem_powersetCard.mp hs).2,SheetMass.freshCount,
      Nat.descFactorial_eq_zero_iff_lt.mpr (show n < k by omega)]

theorem levy_eq (n R t h D : ℕ) (lo : n ≤ 73)
    (hn : n ≤ _root_.Uniform2754.Levy.count R h)
    (hd : need n t h R ≤ D) (hc : check R h = true) :
    levy n R t h =
      (_root_.Uniform2754.Levy.bill R h (need n t h R) n (table R h D h) : ℚ) / 2048^n := by
  rw [levy_card n R t h hn,_root_.Uniform2754.Levy.bill,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun k hk => ?_
  have le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [high_eq R h _ D k hd (le.trans lo) hc,SheetMass.freshCount]
  push_cast
  rw [div_pow,one_pow,eq_div_iff (by positivity)]
  conv_lhs =>
    enter [2]
    rw [← Nat.add_sub_of_le le,pow_add]
  field_simp

theorem levy_of_claim {n R t h d p : ℕ} {xs : List Claim}
    (a : accepts R h xs = true) (mem : (n,d,p) ∈ xs) (hd : need n t h R = d) :
    levy n R t h = (p : ℚ) / 2048^n := by
  obtain ⟨hc,hn,le,cut,hp⟩ := accepted a mem
  subst d
  rw [levy_eq n R t h (R*2^h) hn le cut hc,hp]

#print axioms levy_eq
#print axioms levy_of_claim
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Plan
