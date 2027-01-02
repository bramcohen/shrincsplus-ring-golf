import Uniform2752RetainedPrefixDeductions
import Uniform2752LargeSweepProcess

/-! Identify the short-lag numerator on integer intervals with the
excess used in the donor calculation on bit strings. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor Contacts.Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem encoded {n t : ℕ} (lt : t < 2^n) :
    ∃ b : Reentry.Bits n, encode n b = t := by
  let f := fun b : Reentry.Bits n => (⟨encode n b,small n b⟩ : Fin (2^n))
  have inj : Function.Injective f := fun _ _ eq => faithful n (congrArg Fin.val eq)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,(bitCount n).trans (Fintype.card_fin _).symm⟩
  obtain ⟨b,eq⟩ := bij.2 ⟨t,lt⟩
  exact ⟨b,congrArg Fin.val eq⟩

theorem lag_iff (x d z : ℕ) :
    (Fresh.fiber (x*2^d) (2^d) z).Nonempty ↔ (Reentry.fiber x d z).Nonempty := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨bounds,eq⟩ := mem_filter.mp hy
    obtain ⟨lo,hi⟩ := mem_Ico.mp bounds
    obtain ⟨b,hb⟩ := encoded (n := d) (t := y-x*2^d) (by omega)
    refine ⟨b,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change (x*2^d + encode d b) % 2049 = z
    rw [hb,Nat.add_sub_of_le lo]
    exact eq
  exact fun h => card_pos.mp ((card_pos.mpr h).trans_le (lag_count x d z))

def leg (a b : Interval) : Leg := ⟨a.finish,b.start,a.dst,b.src⟩

theorem delta_eq (x d z : ℕ) :
    Local.delta (x*2^d) d z = (lagExtra x d z : ℚ) := by
  unfold Local.delta lagExtra
  split
  next h =>
    rw [if_pos (show d ≤ 10 ∧ (Reentry.fiber x d z).Nonempty from ⟨h.1,(lag_iff x d z).mp h.2⟩)]
    rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  next h =>
    rw [if_neg (show ¬ (d ≤ 10 ∧ (Reentry.fiber x d z).Nonempty) from
      fun k => h ⟨k.1,(lag_iff x d z).mpr k.2⟩),Nat.cast_zero]

theorem increment_eq (a b : Interval) (lt : a.finish < b.start) :
    increment a b = (leg a b).delta * 2048 := by
  rw [increment,delta_eq,Leg.delta,if_pos (show (leg a b).live from lt)]
  exact (div_mul_cancel₀ _ (by norm_num : (2048:ℚ) ≠ 0)).symm

theorem leg_rate (a b : Interval) (lt : a.finish < b.start) :
    increment a b = ((leg a b).delta / 2^(b.finish-b.start)) * scale b := by
  rw [increment_eq _ _ lt,scale]
  field_simp

#print axioms lag_iff
#print axioms leg_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
