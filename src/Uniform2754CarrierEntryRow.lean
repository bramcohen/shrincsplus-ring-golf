import Uniform2754CarrierPhysicalRow

/-! Reduce a day-32 roll to an entry comparison for each live source.
A raw term counts only if its seed covers that source's terminal value. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section

def sourceLane (T : Table) (H k K j : ℕ) (p : Census) (r : Ranked) (ws : List ℕ) :=
  ∑ i ∈ range (r.a+1), ∑ b ∈ range (H+1),
    if p = terminal i b ∧ T p * 2^96 ≤ unscale H (r.seeds i) b then
      lane true (rawBlock r k i ws) (terminal i b) ⟨k,K-k,j,0,0⟩ else 0

def sourceMenu (T : Table) (H k K j : ℕ) (p : Census) (r : Ranked) :=
  ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (sourceLane T H k K j p r)).sum

def sourcePrice (T : Table) (H k K j : ℕ) (p : Census) (rs : List Ranked) :=
  (rs.map (sourceMenu T H k K j p)).sum

theorem collect_one {d : ℕ} (P : Finset Census) (T : Table) (z : Census) (x y : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ p ∈ P, T p * 2^d * (if p=z ∧ T p * 2^d ≤ x then y else 0)) ≤ x*y := by
  by_cases hz : z ∈ P
  · rw [sum_eq_single_of_mem z hz]
    · split
      · rename_i h
        exact mul_le_mul_of_nonneg_right h.2 hy
      · rw [mul_zero]
        exact mul_nonneg hx hy
    · intro p _ hp
      simp [hp]
  · rw [sum_eq_zero]
    · exact mul_nonneg hx hy
    · intro p hp
      have h : p ≠ z := fun e => hz (e ▸ hp)
      simp [h]

variable {n k K : ℕ} {rs : List Ranked}

theorem collect_path (P : Finset Census) (T : Table) (H j : ℕ)
    (shape : rs.all (shaped n k K) = true)
    {r : Ranked} (hr : r ∈ rs) {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) :
    (∑ p ∈ P, T p * 2^96 * sourceLane T H k K j p r ws) ≤ fixedLane r H k K j ws := by
  simp only [sourceLane,mul_sum,fixedLane]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  have hn : 0 ≤ unscale H (r.seeds i) b := by
    unfold unscale unitAt
    split <;> positivity
  exact collect_one (d:=96) P T (terminal i b) _ _ hn
    (laneNN true (raw_valid shape hr hw (Nat.le_of_lt_succ (mem_range.mp hi))) _ _)

theorem collect_list {d : ℕ} {α : Type} (P : Finset Census) (T : Table) (xs : List α)
    (f : Census → α → ℚ) (g : α → ℚ)
    (h : ∀ x ∈ xs, (∑ p ∈ P, T p * 2^d * f p x) ≤ g x) :
    (∑ p ∈ P, T p * 2^d * (xs.map (f p)).sum) ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem collect (P : Finset Census) (T : Table) (H j : ℕ)
    (shape : rs.all (shaped n k K) = true) :
    (∑ p ∈ P, T p * 2^96 * sourcePrice T H k K j p rs) ≤
      (rs.map (fixedMenu H k K j)).sum := by
  apply collect_list (d:=96) P T rs (sourceMenu T H k K j)
  intro r hr
  exact collect_list (d:=96) P T _ (fun p => sourceLane T H k K j p r) _
    fun _ hw => collect_path P T H j shape hr hw

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem roll_cap (S : Step) (T : Table) (H j q : ℕ)
    (shape : rs.all (shaped n k K) = true)
    (nn : good T)
    (entries : ∀ p ∈ S.source, T p ≠ 0 →
      entry S p ⟨k,K-k,j,0,0⟩ * 2^672 ≤ sourcePrice T H k K j p rs)
    (paid : Ranked.amount H j rs ≤ ((H.factorial * 256^H * q : ℕ) : ℚ)) :
    roll S T ⟨k,K-k,j,0,0⟩ ≤ (q : ℚ) / 2^768 := by
  apply le_trans _ (target_cap shape paid)
  apply (le_div_iff₀ (by norm_num : (0:ℚ) < 2^768)).mpr
  apply le_trans _ (collect S.source T H j shape)
  rw [roll,sum_mul]
  refine sum_le_sum fun p hp => ?_
  by_cases h : T p = 0
  · simp [h]
  · calc
      _ = T p * 2^96 * (entry S p ⟨k,K-k,j,0,0⟩ * 2^672) := by
        rw [show (768:ℕ) = 96+672 by decide,pow_add]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (entries p hp h) (mul_nonneg (nn p) (by norm_num))

#print axioms roll_cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
