import JointGuard
import Allocation
namespace Short2755.Primary.Shared
set_option maxHeartbeats 4000000
structure Growth where
  direct : Path
  extra : Path
def Growth.full (a : Growth) : Path := ⟨a.direct.value + a.extra.value, add_nonneg a.direct.pos a.extra.pos⟩
def inc (a : Growth) := lightPath a.full - lightPath a.direct

theorem incBounds (a : Growth) : 0 ≤ inc a ∧ inc a ≤ a.extra.value := by
  have h : a.direct.value ≤ a.full.value := le_add_of_nonneg_right a.extra.pos
  constructor
  · exact sub_nonneg.mpr (min_le_min h le_rfl)
  · unfold inc lightPath clip
    rcases le_total a.direct.value (2*d .equal) with u|u
    · rw [min_eq_left u]
      exact sub_le_iff_le_add'.mpr (min_le_left _ _)
    · rw [min_eq_right u]
      exact (sub_nonpos.mpr (min_le_right _ _)).trans a.extra.pos

-- New cross terms between distinct indices. This is zero on a singleton,
-- even when its repair mass is positive.
def newCross : List Growth → ℚ
  | [] => 0
  | p::ps =>
    2 * inc p * (ps.map (fun a => lightPath a.full)).sum +
    2 * lightPath p.direct * (ps.map inc).sum + newCross ps

theorem incSum (ps : List Growth) :
    (ps.map (fun a => lightPath a.full)).sum =
      (ps.map (fun a => lightPath a.direct)).sum + (ps.map inc).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold inc
    ring

theorem crossSplit (ps : List Growth) :
    cross (ps.map Growth.full) = cross (ps.map Growth.direct) + newCross ps := by
  induction ps with
  | nil => simp [cross,newCross]
  | cons p ps ih =>
    simp only [List.map_cons,cross,newCross,ih,List.map_map,Function.comp_def]
    rw [incSum]
    unfold inc
    ring

theorem positiveCross (ps : List Growth) : 0 ≤ newCross ps := by
  induction ps with
  | nil => simp [newCross]
  | cons p ps ih =>
    rw [newCross]
    have hl : 0 ≤ (ps.map (fun a => lightPath a.full)).sum := by
      simpa [Function.comp_def] using (pairs (ps.map Growth.full)).1
    have hu : 0 ≤ (ps.map inc).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact (incBounds a).1
    have hp := (incBounds p).1
    have hd := (compare p.direct).1
    positivity

theorem breakdown (ps : List Growth) :
    let l := ps.map Growth.full
    (l.map heavyPath).sum + (l.map lightPath).sum^2/(4*d .equal) =
    (l.map selfCost).sum + cross (ps.map Growth.direct)/(4*d .equal) +
      newCross ps/(4*d .equal) := by
  dsimp only
  rw [(accounting _).2, crossSplit, add_div, add_assoc]

-- Apply the selected base allocation to a path and allow an additional
-- nonnegative fully charged amount, e.g. two simultaneous repairs.
theorem partialDiagonal (l : List PathRepair.Slice) (x extra : ℚ)
    (he : 0 ≤ extra) (hx : 0 ≤ x + (l.map PathRepair.Slice.mass).sum)
    (slots : (l.map PathRepair.Slice.weight).sum = 23/512) :
    price (x + (l.map PathRepair.Slice.mass).sum + extra) ≤
      price x * (512/489) + (l.map PathRepair.Slice.bill).sum + extra := by
  have h := PathRepair.combined (x:=x) (b:=489/512) l (by norm_num)
    (by norm_num) (by rw [slots]; norm_num) hx
  have a : clip (x + (l.map PathRepair.Slice.mass).sum) ≤
      x + (l.map PathRepair.Slice.mass).sum + extra :=
    (min_le_left _ _).trans (le_add_of_nonneg_right he)
  apply (optimal a).trans
  unfold price at h ⊢
  linarith only [h]
#print axioms breakdown
#print axioms positiveCross
#print axioms partialDiagonal
end Short2755.Primary.Shared
