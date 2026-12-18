import Power
namespace Short2755.Primary.Shared
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

-- Normalize before combining paths within a single history.
structure Path where
  value : ℚ
  pos : 0 ≤ value
def lightPath (p : Path) := clip p.value
def heavyPath (p : Path) := p.value-lightPath p
def selfCost (p : Path) := price p.value
def cross : List Path → ℚ
  | [] => 0
  | p::ps => 2 * lightPath p * (ps.map lightPath).sum + cross ps

theorem accounting (ps : List Path) :
    (ps.map heavyPath).sum + (ps.map lightPath).sum = (ps.map Path.value).sum ∧
    (ps.map heavyPath).sum + (ps.map lightPath).sum ^ 2 / (4*d .equal) =
      (ps.map selfCost).sum + cross ps / (4*d .equal) := by
  induction ps with
  | nil => simp [cross]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ih
    have h : selfCost p = heavyPath p + lightPath p ^ 2 / (4*d .equal) := rfl
    have e : heavyPath p + lightPath p = p.value := sub_add_cancel _ _
    simp only [List.map_cons,List.sum_cons,cross,h]
    constructor
    · linarith only [e,a]
    · simp only [div_eq_mul_inv] at b ⊢
      linarith only [b]

theorem compare (p : Path) :
    0 ≤ lightPath p ∧ lightPath p ≤ p.value ∧ 0 ≤ heavyPath p := by
  have hd := (repricing .equal).1
  have h : lightPath p ≤ p.value := min_le_left _ _
  exact ⟨le_min p.pos (by positivity),h,sub_nonneg.mpr h⟩

-- Ordinary products bound all ordered light pairs. Distinct indices
-- can have equal numerical values.
def uncut : List Path → ℚ
  | [] => 0
  | p::ps => 2*p.value*(ps.map Path.value).sum + uncut ps

theorem pairs (ps : List Path) :
    0 ≤ (ps.map lightPath).sum ∧ (ps.map lightPath).sum ≤ (ps.map Path.value).sum ∧
    cross ps ≤ uncut ps := by
  induction ps with
  | nil => simp [cross,uncut]
  | cons p ps ih =>
    obtain ⟨hz,hv,_⟩ := compare p
    obtain ⟨a,b,c⟩ := ih
    simp only [List.map_cons,List.sum_cons,cross,uncut]
    exact ⟨add_nonneg hz a,add_le_add hv b,add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) b a
        (mul_nonneg (by norm_num) p.pos)) c⟩

theorem pathBound (k : ℕ) (ps : List Path) (root : Path → ℚ)
    (positive : ∀ p ∈ ps, 0 ≤ root p)
    (upper : ∀ p ∈ ps, p.value ≤ ((k:ℚ)+2)*d .equal*(root p)^(k+1)) :
    (ps.map heavyPath).sum + (ps.map lightPath).sum ^ 2 / (4*d .equal) ≤
      (ps.map (fun p => ((k:ℚ)+1)*d .equal*(root p)^(k+2))).sum +
        uncut ps / (4*d .equal) := by
  have hd := (repricing .equal).1
  rw [(accounting ps).2]
  apply add_le_add _ (div_le_div_of_nonneg_right (pairs ps).2.2 (by positivity))
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (power k p.pos (positive p (by simp)) (upper p (by simp)))
      (ih (fun x hx => positive x (List.mem_cons_of_mem _ hx))
        (fun x hx => upper x (List.mem_cons_of_mem _ hx)))
#print axioms pathBound
end Short2755.Primary.Shared
