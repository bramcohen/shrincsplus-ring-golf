import Uniform2754ChainGuard
namespace Uniform2754.ChainGuard
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Saturate
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

theorem inc (k : ℕ) (sq : Bool) (i : ℕ) (hi : i < 4) :
    cell k i sq ≤ cell k (i+1) sq := by
  rw [simpleEq,simpleEq,reduced k i sq (by omega),reduced k (i+1) sq (by omega)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  by_cases h : 4 ≤ k
  · simp [cellNum,h]
  interval_cases k <;> interval_cases i <;> cases sq <;> decide

theorem valid (c : Kind) : 0 ≤ rate c ∧ rate c ≤ 1 := by
  cases c <;> norm_num [rate,tightEdge]

theorem rises (k : ℕ) (sq : Bool) (L : List Kind) (i : ℕ) (hi : i ≤ 4) :
    run (fun r => cell k r sq) (L.map rate) i ≤
      run (fun r => cell k r sq) (L.map rate) (min 4 (i+1)) := by
  induction L generalizing i with
  | nil =>
    simp only [List.map_nil,run,min_eq_right hi]
    by_cases h : i=4
    · subst i;exact le_rfl
    simp only [min_eq_right (show i+1 ≤ 4 by omega)]
    exact inc k sq i (by omega)
  | cons c L ih =>
    rw [List.map_cons,run,run]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih i hi) (sub_nonneg.mpr (valid c).2))
      (mul_le_mul_of_nonneg_left (ih _ (min_le_left _ _)) (valid c).1)

def premium : Kind → Kind
  | .center => .center
  | .older | .fresh => .fresh
  | _ => .free

theorem raise (k : ℕ) (sq : Bool) (L : List Kind) (i : ℕ) (hi : i ≤ 4) :
    run (fun r => cell k r sq) (L.map rate) i ≤
      run (fun r => cell k r sq) ((L.map premium).map rate) i := by
  induction L generalizing i with
  | nil => exact le_rfl
  | cons c L ih =>
    have up : rate c ≤ rate (premium c) := by cases c <;> norm_num [rate,premium,tightEdge]
    simp only [List.map_cons]
    rw [run,run]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih i hi) (sub_nonneg.mpr (valid c).2))
      (mul_le_mul_of_nonneg_left (ih _ (min_le_left _ _)) (valid c).1)) ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr (rises k sq (L.map premium) i hi))]

variable {H : Type} [Fintype H] [DecidableEq H]

theorem premiumCounts (s : H → Kind) :
    population (premium ∘ s) .center = population s .center ∧
    population (premium ∘ s) .fresh = population s .fresh + population s .older ∧
    population (premium ∘ s) .older = 0 ∧
    population (premium ∘ s) .free + population s .center +
      (population s .fresh + population s .older) = Fintype.card H := by
  have total : (∑ _ : H, (1:ℕ)) = Fintype.card H := by simp
  refine ⟨?_,?_,?_,?_⟩
  all_goals simp only [population,card_filter,←sum_add_distrib]
  · have h (c : Kind) : (if premium c=.center then 1 else (0:ℕ)) =
        if c=.center then 1 else 0 := by cases c <;> decide
    exact sum_congr rfl fun j _ => h (s j)
  · have h (c : Kind) : (if premium c=.fresh then 1 else (0:ℕ)) =
        (if c=.fresh then 1 else 0) + (if c=.older then 1 else 0) := by cases c <;> decide
    exact sum_congr rfl fun j _ => h (s j)
  · have h (c : Kind) : (if premium c=.older then 1 else (0:ℕ)) = 0 := by cases c <;> decide
    exact sum_eq_zero fun j _ => h (s j)
  · have h (c : Kind) : (if premium c=.free then 1 else (0:ℕ)) +
        (if c=.center then 1 else 0) + ((if c=.fresh then 1 else 0) + (if c=.older then 1 else 0)) =
        1 := by cases c <;> decide
    rw [←total]
    exact sum_congr rfl fun j _ => h (s j)

theorem padded (g : H → Paired.Status) (sq : Bool) :
    tightPrice g sq ≤ value (ChainBins.count g)
      (Fintype.card H - ChainBins.count g - ((cohort g .fresh).card + (cohort g .older).card))
      0 ((cohort g .fresh).card + (cohort g .older).card) sq := by
  let s := fun j => kind 11 (g j)
  obtain ⟨hk,hz,hw,hq⟩ := premiumCounts s
  have f : population (premium ∘ s) .free = Fintype.card H - population s .center -
      (population s .fresh + population s .older) := by omega
  have y := raise (population s .center) sq (univ.toList.map s) 0 (by decide)
  simp only [List.map_map,Function.comp_def] at y
  refine y.trans_eq ?_
  have p := runPrice (premium ∘ s) sq
  rw [hk,hz,hw,f] at p
  exact p

#print axioms padded
end
end Uniform2754.ChainGuard
