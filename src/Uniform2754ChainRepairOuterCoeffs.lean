import Uniform2754ChainRepairOuterLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
variable {q j : ℕ}
theorem smaller (n q h : ℕ) (y : n ≤ q) : n.descFactorial h  ≤  q.descFactorial h := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ y)

theorem widen (t B m : ℕ) {p : ℚ} (hp : 0 ≤ p)
    (C : ℕ → ℚ) (hc : ∀ i,0 ≤ C i)
    (v : ℕ → ℚ) (hv : ∀ i ≤ q,i≠1 → 0 ≤ v i) (e : n ≤ q) :
    linear C t B m p n v  ≤  linear C t B m p q v := by
  have weight (h) : 0 ≤ C h * (price p B m * base t B ^ h) := by
    have := hc h; unfold price base;positivity
  have v0 := hv 0 (Nat.zero_le _) (by decide)
  unfold linear
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.add_le_add_right e 1)) ?_)
  · refine sum_le_sum fun h he => mul_le_mul_of_nonneg_left ?_ (weight _)
    have z := mem_range.mp he
    refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (smaller n q h e)) v0) ?_
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    apply div_le_div_of_nonneg_right _ (by unfold discount; positivity)
    apply mul_le_mul_of_nonneg_right _ (hv _ (by omega) (by omega))
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (smaller _ _ _ (Nat.sub_le_sub_right e _)))
  intro h he _
  have z := mem_range.mp he
  refine mul_nonneg (weight h) (add_nonneg (mul_nonneg (by positivity) v0) ?_)
  refine sum_nonneg fun i hi => ?_
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  exact div_nonneg (mul_nonneg (by positivity) (hv i (by omega) (by omega)))
    (by unfold discount; positivity)

def coefficient (C : ℕ → ℚ) (t B m : ℕ) (p : ℚ) (n r : ℕ) : ℚ :=
  ∑ h∈range (n+1), C h * (price p B m * base t B ^ h) *
    (if r=0 then (n.descFactorial h : ℚ) else
      if 2 ≤ r ∧ r ≤ h then (count n h r:ℚ)/discount B t^(r-1) else 0)

theorem transpose (C : ℕ → ℚ) (t B m : ℕ) (p : ℚ) (n : ℕ) (v : ℕ → ℚ) :
    linear C t B m p n v = ∑ r∈range (n+1),coefficient C t B m p n r*v r := by
  unfold linear coefficient
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have limit := mem_range.mp hh
  simp only [mul_assoc,←mul_sum]
  refine congrArg (fun z : ℚ => C h*(price p B m*(base t B^h*z))) ?_
  rw [←add_sum_erase _ _ (mem_range.mpr (Nat.zero_lt_succ n)),if_pos rfl]
  congr 1
  symm
  have order : Icc 2 h ⊆ (range (n+1)).erase 0 := by
    intro r u
    obtain ⟨l,z⟩ := mem_Icc.mp u
    exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  rw [←sum_subset order]
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨l,z⟩ := mem_Icc.mp hi
    rw [if_neg (show i ≠ 0 by omega),if_pos (And.intro l z)]
    ring
  intro i u w
  rw [if_neg (mem_erase.mp u).1,if_neg (mt mem_Icc.mpr w),zero_mul]
#print axioms transpose
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

