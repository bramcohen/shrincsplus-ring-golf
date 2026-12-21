import Uniform2754CarrierThirdTable
import Uniform2754CarrierEntryRow

/-! At day 24 each paid source has four live coordinates. The stored
prior is used only on its own demand group and below the load cutoff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section
set_option maxHeartbeats 2000000

def state (i x b c : ℕ) : Census := ⟨i,x,b,c,0⟩

def sourcePath (T : Table) (L k : ℕ) (z p : Census) (r : ThirdMenu) (ws : List ℕ) :=
  if (indices ws).2.1 = r.menu.input.e then
    ∑ x ∈ range (L+1), ∑ i ∈ range (r.a+1), ∑ b ∈ range (L+1), ∑ c ∈ range (L+1),
      if p = state i x b c ∧ T p * 2^144 ≤ r.incoming L i x b c then
        lane false (block r k i ws) (state i x b c) z else 0
  else 0

def sourceMenu (T : Table) (L k : ℕ) (z p : Census) (r : ThirdMenu) :=
  ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (sourcePath T L k z p r)).sum

def sourcePrice (T : Table) (L k : ℕ) (z p : Census) (rs : List ThirdMenu) :=
  (rs.map (sourceMenu T L k z p)).sum

variable {n k a : ℕ} {rs : List ThirdMenu}

theorem block_valid (shape : (rs.map ranked).all (shaped n k (k+a)) = true)
    {r : ThirdMenu} (hr : r ∈ rs) {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a)
    {i : ℕ} (hi : i ≤ r.a) : (block r k i ws).valid :=
  OnePool.raw_valid shape (r:=ranked r) (List.mem_map_of_mem hr) hw hi

theorem collect_path (P : Finset Census) (T : Table) (L : ℕ) (z : Census)
    (shape : (rs.map ranked).all (shaped n k (k+a)) = true)
    {r : ThirdMenu} (hr : r ∈ rs) {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) :
    (∑ p ∈ P, T p * 2^144 * sourcePath T L k z p r ws) ≤ pathTable r L k ws z := by
  by_cases hit : (indices ws).2.1 = r.menu.input.e
  · simp only [sourcePath,pathTable,hit,if_true,mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun c _ => ?_
    have hn : 0 ≤ r.incoming L i x b c := by
      unfold ThirdMenu.incoming
      split <;> positivity
    exact OnePool.collect_one (d:=144) P T (state i x b c) _ _ hn
      (laneNN false (block_valid shape hr hw (Nat.le_of_lt_succ (mem_range.mp hi))) _ _)
  · simp [sourcePath,pathTable,hit]

theorem collect_row (P : Finset Census) (T : Table) (L : ℕ) (z : Census)
    (shape : (rs.map ranked).all (shaped n k (k+a)) = true) :
    (∑ p ∈ P, T p * 2^144 * sourcePrice T L k z p rs) ≤ rowTable L k rs z := by
  apply OnePool.collect_list (d:=144) P T rs (sourceMenu T L k z)
  intro r hr
  exact OnePool.collect_list (d:=144) P T _ (fun p => sourcePath T L k z p r) _
    fun _ hw => collect_path P T L z shape hr hw

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem row_cover (S : Step) (T : Table) (L : ℕ) (z : Census)
    (shape : (rs.map ranked).all (shaped n k (k+a)) = true) (nn : good T)
    (cover : ∀ p ∈ S.source, T p ≠ 0 →
      entry S p z * 2^672 ≤ sourcePrice T L k z p rs) :
    roll S T z * 2^816 ≤ rowTable L k rs z := by
  apply le_trans _ (collect_row S.source T L z shape)
  rw [roll,sum_mul]
  refine sum_le_sum fun p hp => ?_
  by_cases h : T p = 0
  · simp [h]
  · calc
      _ = T p * 2^144 * (entry S p z * 2^672) := by
        rw [show (816:ℕ) = 144+672 by decide,pow_add]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (cover p hp h) (mul_nonneg (nn p) (by norm_num))

theorem moment_cover {L h lo hi : ℕ} {rows : ℕ → List ThirdMenu}
    (S : Step) (T : Table) (le : h ≤ L) (nn : good T)
    (shape : validRows n k h lo hi rows = true)
    (cover : ∀ a ∈ bands h lo hi, ∀ z ∈ targets k h a, ∀ p ∈ S.source, T p ≠ 0 →
      entry S p z * 2^672 ≤ sourcePrice T L k z p (rows a))
    (s t : ℕ) (cap : ℚ)
    (paid : _root_.Uniform2754.CarrierThird.grid L h lo hi rows s t / (3^h * 2^816) ≤ cap) :
    tableMoment (roll S T) k h lo hi s t ≤ cap := by
  apply le_trans _ (targets_bound le shape s t cap paid)
  apply (le_div_iff₀ (by positivity : (0:ℚ) < 2^816)).mpr
  apply table_bound
  intro a ha z hz
  exact row_cover S T L z (List.all_eq_true.mp shape a ha) nn (cover a ha z hz)

#print axioms moment_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
