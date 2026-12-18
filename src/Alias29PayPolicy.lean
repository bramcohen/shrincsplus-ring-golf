import Alias29PayStep
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
def ordinaryPay (b k r : ℕ) (F : Next) : Mode.Pay := fun z h t n flags =>
  if t≥7 then F z 0 else if k=0 then (n:ℚ)/radix b*F z 0 else regular b k r F z h t n flags
def extraPay (b k : ℕ) (F : Next) : Pay := fun z t n flags =>
  if t≥7 ∨ k=0 then 0 else extra b F z t n flags
def validTag (k : ℕ) (tag : ℕ → ℕ → Bool) :=
  ∀ t i, t≥7 ∨ k=0 ∨ i=0 → tag t i=false
theorem binTotal (b n : ℕ) (hn : n ≤ radix b) :
    ∑ i ∈ range 12, (bin (radix b) n i:ℚ)/(radix b*2048) = (n:ℚ)/radix b := by
  have hr := (limits b).1
  have hp : (0:ℚ) < radix b := by exact_mod_cast hr
  by_cases h : n=0
  · subst n
    simp [bin]
  have hl : 1 ≤ ((n:ℚ)/radix b)*2^11 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    have : radix b ≤ n * 2^11 := by have := (limits b).2; norm_num; omega
    exact_mod_cast this
  refine Eq.trans ?_ (tentLaw 11 _ hl ((div_le_one hp).mpr (Nat.cast_le.mpr hn))).2
  exact sum_congr rfl fun i hi => binEq _ _ _ hr (Nat.le_of_lt_succ (mem_range.mp hi))
theorem regular_zero (b k r : ℕ) (F : Next) (z : Count) (h t n : ℕ) (flags : ℕ → Prop)
    (hz : r=0 ∨ z.k=0) (hn : n ≤ radix b) :
    regular b k r F z h t n flags = (n:ℚ)/radix b*F z 0 := by
  simp only [regular,Frame.gridPay,laneUnit,laneIndex,hz,if_true]
  rw [← binTotal b n hn,sum_mul,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  ring
#print axioms regular_zero
end
end Short2755.Primary.RootGame.Alias29.Reentry
