import Uniform2754CarrierFourthTable
import Uniform2754CarrierEntryRow

/-! Compare an arbitrary physical step with the complete paid row.
Incoming states in each group and load slice are counted once. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section
set_option maxHeartbeats 2000000

def sourcePath (k u : ℕ) (lo hi : ℕ → ℕ) (z p : Census) (r : FourthMenu) (ws : List ℕ) :=
  if (indices ws).2.1 = r.menu.input.e then
    ∑ i ∈ range (r.a+1), ∑ h ∈ range (k+u-i+1),
      if p ∈ states i h (lo r.group) (hi r.group) then lane false (block r k i ws) p z else 0
  else 0

def sourceMenu (k u : ℕ) (lo hi : ℕ → ℕ) (z p : Census) (r : FourthMenu) :=
  ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (sourcePath k u lo hi z p r)).sum

def sourcePrice (k u : ℕ) (lo hi : ℕ → ℕ) (z p : Census) (rs : List FourthMenu) :=
  (rs.map (sourceMenu k u lo hi z p)).sum

variable {n k u a b : ℕ} {rs : List FourthMenu}

theorem block_valid {r : FourthMenu} (shape : valid n k u a b r = true)
    {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a)
    {i : ℕ} (hi : i ≤ r.a) : (block r k i ws).valid := by
  have sh : [ranked r].all (shaped n k (r.a+r.menu.input.e)) = true := by
    rw [valid,Bool.and_eq_true] at shape
    simp [shape.1]
  exact OnePool.raw_valid sh (r:=ranked r) (by simp) hw hi

theorem collect_path (P : Finset Census) (T : Table) (nn : good T) (lo hi : ℕ → ℕ) (z : Census)
    {r : FourthMenu} (shape : valid n k u a b r = true)
    {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) :
    (∑ p ∈ P, T p * 2^0 * sourcePath k u lo hi z p r ws) ≤ pathTable T k u lo hi r ws z := by
  by_cases hit : (indices ws).2.1 = r.menu.input.e
  · simp only [sourcePath,pathTable,hit,if_true,mul_sum,pow_zero,mul_one,blockTable]
    rw [sum_comm]
    refine sum_le_sum fun i hi' => ?_
    rw [sum_comm]
    refine sum_le_sum fun h _ => ?_
    simp only [mul_ite,mul_zero,← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => (mem_filter.mp hp).2
    · intro p _ _
      exact mul_nonneg (nn p) (laneNN false
        (block_valid shape hw (Nat.le_of_lt_succ (mem_range.mp hi'))) p z)
  · simp [sourcePath,pathTable,hit]

theorem row_cover (S : Step) (T : Table) (nn : good T) (lo hi : ℕ → ℕ) (z : Census)
    (shape : rs.all (valid n k u a b) = true)
    (cover : ∀ p ∈ S.source, T p ≠ 0 → entry S p z * 2^672 ≤ sourcePrice k u lo hi z p rs) :
    roll S T z * 2^672 ≤ rowTable T k u lo hi rs z := by
  rw [roll,sum_mul]
  apply le_trans (b:=∑ p ∈ S.source, T p * 2^0 * sourcePrice k u lo hi z p rs)
  · refine sum_le_sum fun p hp => ?_
    by_cases live : T p = 0
    · simp [live]
    rw [pow_zero,mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left (cover p hp live) (nn p)
  · apply OnePool.collect_list (d:=0) S.source T rs (sourceMenu k u lo hi z)
    intro r hr
    exact OnePool.collect_list (d:=0) S.source T _ (fun p => sourcePath k u lo hi z p r) _
      fun _ hw => collect_path S.source T nn lo hi z (List.all_eq_true.mp shape r hr) hw

#print axioms row_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
