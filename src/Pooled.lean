import Residual
namespace Short2755.Primary.RepairPool
open Shared
set_option maxHeartbeats 6000000
def light (ps : List Path) := (ps.map lightPath).sum
def gross (ps : List Path) := (ps.map Path.value).sum
def diag (ps : List Path) := (ps.map selfCost).sum
def old (ps : List Growth) := ps.map Growth.direct
def full (ps : List Growth) := ps.map Growth.full
def relief (s : ℚ) := (max (s-2*d .equal) 0)^2
def spare (ps : List Growth) :=
  (ps.map fun p => inc p * (4*d .equal-lightPath p.direct-lightPath p.full)).sum

-- Keep at most 2d of the original aggregate light mass.
theorem adjust {x s : ℚ} (hs : s ≤ x) :
    price x ≤ x-s+(s^2-relief s)/(4*d .equal) := by
  have hd := (repricing .equal).1
  unfold relief
  rcases le_total s (2*d .equal) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact optimal hs
  · rw [max_eq_left (sub_nonneg.mpr h)]
    apply (optimal (h.trans hs)).trans
    apply le_of_eq
    field_simp
    ring

theorem decomposition (ps : List Path) :
    gross ps - light ps + (light ps)^2/(4*d .equal) =
      diag ps + cross ps/(4*d .equal) := by
  unfold gross light diag
  rw [← (accounting ps).1,add_sub_cancel_right]
  exact (accounting ps).2

theorem oldLight (ps : List Growth) : light (old ps) ≤ gross (full ps) := by
  apply (pairs (old ps)).2.1.trans
  unfold old full gross
  simp only [List.map_map, Function.comp_def]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (le_add_of_nonneg_right p.extra.pos) ih

theorem saved (ps : List Growth) :
    gross (full ps) - gross (old ps) + diag (old ps) =
      diag (full ps) + spare ps / (4*d .equal) := by
  have hd := (repricing .equal).1
  induction ps with
  | nil => simp [gross,old,full,diag,spare]
  | cons p ps ih =>
    have a : p.full.value - p.direct.value + selfCost p.direct =
        selfCost p.full + inc p * (4*d .equal-lightPath p.direct-lightPath p.full)/(4*d .equal) := by
      unfold selfCost price inc lightPath
      field_simp
      ring
    simp only [gross,full,old,diag,spare,List.map_cons,List.sum_cons] at ih ⊢
    rw [add_div]
    linarith only [ih,a]

def extra (ps : List Growth) :=
  min (newCross ps - relief (light (full ps))) (spare ps - relief (light (old ps)))

theorem pool (ps : List Growth) :
    price (gross (full ps)) ≤ diag (full ps) +
      cross (old ps)/(4*d .equal) + extra ps/(4*d .equal) := by
  have hd := (repricing .equal).1
  unfold extra
  rw [← min_div_div_right (by positivity : (0:ℚ) ≤ 4*d .equal), ← min_add_add_left, le_min_iff]
  constructor
  · have h := adjust (show light (full ps) ≤ gross (full ps) from (pairs (full ps)).2.1)
    change price (gross (full ps)) ≤ gross (full ps) - light (full ps) + _ at h
    rw [sub_div, ← add_sub_assoc, decomposition, show cross (full ps) =
      cross (old ps) + newCross ps from crossSplit ps, add_div] at h
    rw [sub_div]
    linarith only [h]
  · have h := adjust (oldLight ps)
    rw [sub_div] at h ⊢
    linarith only [h,decomposition (old ps),saved ps]
#print axioms adjust
#print axioms saved
#print axioms pool
end Short2755.Primary.RepairPool

namespace Short2755.Primary.RepairPool
open Shared
set_option maxHeartbeats 6000000

theorem small (ps : List Path) (h : light ps < 2*d .equal) :
    gross ps = light ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := (compare p).1
    have hr : 0 ≤ light ps := (pairs ps).1
    change lightPath p + light ps < 2*d .equal at h
    have ha : p.value = lightPath p := by
      apply Eq.symm
      apply min_eq_left
      by_contra! hn
      have he : lightPath p = 2*d .equal := min_eq_right hn.le
      linarith only [he,hr,h]
    change p.value + gross ps = lightPath p + light ps
    rw [ha,ih (by linarith only [h,hp])]

theorem exactCharge (ps : List Path) :
    price (gross ps) = diag ps + cross ps/(4*d .equal) - relief (light ps)/(4*d .equal) := by
  have hd := (repricing .equal).1
  rw [← decomposition]
  unfold price clip relief
  rcases lt_or_ge (light ps) (2*d .equal) with h|h
  · rw [small ps h,min_eq_left h.le,max_eq_right (sub_nonpos.mpr h.le)]
    ring
  · have hx : 2*d .equal ≤ gross ps := h.trans (pairs ps).2.1
    rw [min_eq_right hx,max_eq_left (sub_nonneg.mpr h)]
    field_simp
    ring

-- Exact nonnegative interaction separating changes in the pooled price
-- from changes already charged on individual paths.
def interaction (ps : List Growth) :=
  (newCross ps + relief (light (old ps)) - relief (light (full ps))) / (4*d .equal)

theorem identity (ps : List Growth) :
    price (gross (full ps)) = price (gross (old ps)) +
      (diag (full ps)-diag (old ps)) + interaction ps := by
  rw [exactCharge, exactCharge, show cross (full ps) =
      cross (old ps) + newCross ps from crossSplit ps]
  unfold interaction
  ring

theorem exposureCap (ps : List Growth) :
    interaction ps ≤ min (newCross ps) (spare ps) / (4*d .equal) := by
  have hd := (repricing .equal).1
  have h := pool ps
  rw [identity, exactCharge] at h
  have hm : light (old ps) ≤ light (full ps) := by
    have hu : 0 ≤ (ps.map inc).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact (incBounds a).1
    unfold light old full
    simp only [List.map_map,Function.comp_def]
    rw [incSum]
    exact le_add_of_nonneg_right hu
  have ht : relief (light (old ps)) ≤ relief (light (full ps)) :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hm _) le_rfl) _
  have pos : 0 < 4*d .equal := by positivity
  rw [← min_div_div_right pos.le,le_min_iff]
  constructor
  · unfold interaction
    exact div_le_div_of_nonneg_right (by linarith only [ht]) pos.le
  · have h2 := div_le_div_of_nonneg_right
      (show extra ps ≤ spare ps - relief (light (old ps)) from min_le_right _ _) pos.le
    rw [sub_div] at h2
    linarith only [h,h2]
#print axioms identity
#print axioms exposureCap
end Short2755.Primary.RepairPool
