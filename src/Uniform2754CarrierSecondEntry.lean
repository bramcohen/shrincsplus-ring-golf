import Uniform2754CarrierSecondLane
import Uniform2754CarrierEntryRow

/-! A prior day-32 value scaled by 2^144 may use only paths whose
stored seed pays it. The menu and rank scale is again 2^672. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section

def prior (i x h : ℕ) : Census := ⟨i,x,h,0,0⟩

def priorLane (T : Table) (H k K x b y : ℕ) (p : Census) (r : SecondMenu) (ws : List ℕ) :=
  ∑ i ∈ range (r.a+1), ∑ h ∈ range (H+1),
    if p = prior i x h ∧ T p * 2^144 ≤ r.seed H x i h then
      lane false (rawBlock (asRanked r) k i ws) (prior i x h) ⟨k,K-k,b,y,0⟩ else 0

def priorMenu (T : Table) (H k K b y : ℕ) (p : Census) (r : SecondMenu) :=
  ∑ v ∈ range (b+1), ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map
    (priorLane T H k K (b-v) b y p r)).sum

def priorPrice (T : Table) (H k K b y : ℕ) (p : Census) (rs : List SecondMenu) :=
  (rs.map (priorMenu T H k K b y p)).sum

variable {n k K : ℕ} {rs : List SecondMenu}

theorem collect_prior (P : Finset Census) (T : Table) (H b y : ℕ)
    (shape : (rs.map asRanked).all (shaped n k K) = true) :
    (∑ p ∈ P, T p * 2^144 * priorPrice T H k K b y p rs) ≤ SecondMenu.cost H b y rs := by
  rw [second_cost rs H k K b y n shape]
  apply collect_list (d:=144) P T rs (priorMenu T H k K b y)
  intro r hr
  have mem : asRanked r ∈ rs.map asRanked := List.mem_map_of_mem hr
  simp only [priorMenu,secondPaths,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  apply collect_list (d:=144) P T _ (fun p => priorLane T H k K (b-v) b y p r)
  intro ws hw
  simp only [priorLane,secondLane,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  refine sum_le_sum fun h _ => ?_
  have nn : 0 ≤ r.seed H (b-v) i h := by
    unfold SecondMenu.seed
    split <;> positivity
  exact collect_one (d:=144) P T (prior i (b-v) h) _ _ nn
    (laneNN false (raw_valid shape mem hw (Nat.le_of_lt_succ (mem_range.mp hi))) _ _)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem second_roll (S : Step) (T : Table) (H b y q : ℕ)
    (shape : (rs.map asRanked).all (shaped n k K) = true)
    (nn : good T)
    (entries : ∀ p ∈ S.source, T p ≠ 0 →
      entry S p ⟨k,K-k,b,y,0⟩ * 2^672 ≤ priorPrice T H k K b y p rs)
    (paid : SecondMenu.cost H b y rs ≤ q) :
    roll S T ⟨k,K-k,b,y,0⟩ ≤ (q : ℚ) / 2^816 := by
  apply (le_div_iff₀ (by norm_num : (0:ℚ) < 2^816)).mpr
  apply le_trans _ ((collect_prior S.source T H b y shape).trans paid)
  rw [roll,sum_mul]
  refine sum_le_sum fun p hp => ?_
  by_cases h : T p = 0
  · simp [h]
  · calc
      _ = T p * 2^144 * (entry S p ⟨k,K-k,b,y,0⟩ * 2^672) := by
        rw [show (816:ℕ) = 144+672 by decide,pow_add]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (entries p hp h) (mul_nonneg (nn p) (by norm_num))

#print axioms second_roll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
