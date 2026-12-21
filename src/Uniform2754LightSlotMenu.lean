import Uniform2754LightCostBridge

/-! UNTESTED. Partition the source transition by the six continuation
groups and the four hit values, including the saturated row. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

def slotGroupIndex (s : ℕ) (j : Bool) := 3*j.toNat + min s 2
def slotHitIndex (c s : ℕ) (t : Fin 4) := if s = c then 0 else t.val

def slotPart (c : ℕ) (f : ℕ → Bool → Fin 4 → ℕ) (g d : ℕ) :=
  ∑ s ∈ range (c+1), ∑ j : Bool, ∑ t : Fin 4,
    if slotGroupIndex s j = g ∧ slotHitIndex c s t = d then f s j t else 0

private theorem slot_single (c s : ℕ) (j : Bool) (t : Fin 4) (v : ℕ) (a : ℕ → ℕ → ℕ) :
    (∑ g ∈ range 6, ∑ d ∈ range 4,
      a g d * (if slotGroupIndex s j = g ∧ slotHitIndex c s t = d then v else 0)) =
      a (slotGroupIndex s j) (slotHitIndex c s t) * v := by
  have hg : slotGroupIndex s j ∈ range 6 := by
    rw [mem_range]
    cases j <;> simp [slotGroupIndex, Bool.toNat] <;> omega
  have hd : slotHitIndex c s t ∈ range 4 := by
    rw [mem_range]
    unfold slotHitIndex
    split
    · decide
    · exact t.isLt
  rw [sum_eq_single_of_mem _ hg]
  · rw [sum_eq_single_of_mem _ hd]
    · simp
    · intro d _ ne
      simp [Ne.symm ne]
  · intro g _ ne
    simp [Ne.symm ne]

private theorem slot_swap {α : Type} (S : Finset α) (f : ℕ → ℕ → α → ℕ) :
    (∑ g ∈ range 6, ∑ d ∈ range 4, ∑ x ∈ S, f g d x) =
      ∑ x ∈ S, ∑ g ∈ range 6, ∑ d ∈ range 4, f g d x := by
  calc
    _ = ∑ g ∈ range 6, ∑ x ∈ S, ∑ d ∈ range 4, f g d x :=
      sum_congr rfl fun g _ => sum_comm
    _ = _ := sum_comm

theorem slot_group_sum (c : ℕ) (f : ℕ → Bool → Fin 4 → ℕ) (a : ℕ → ℕ → ℕ) :
    (∑ g ∈ range 6, ∑ d ∈ range 4, a g d * slotPart c f g d) =
      ∑ s ∈ range (c+1), ∑ j : Bool, ∑ t : Fin 4,
        a (slotGroupIndex s j) (slotHitIndex c s t) * f s j t := by
  simp only [slotPart, mul_sum]
  rw [slot_swap]
  refine sum_congr rfl fun s _ => ?_
  rw [slot_swap]
  refine sum_congr rfl fun j _ => ?_
  rw [slot_swap]
  exact sum_congr rfl fun t _ => slot_single c s j t (f s j t) a

#print axioms slot_group_sum
/-- Each continuation group may use a different pair of coefficients. -/
theorem slot_group_dependent (c : ℕ) (f : ℕ → ℕ → Bool → Fin 4 → ℕ) (a : ℕ → ℕ → ℕ) :
    (∑ g ∈ range 6, ∑ d ∈ range 4, a g d * slotPart c (f g) g d) =
      ∑ s ∈ range (c+1), ∑ j : Bool, ∑ t : Fin 4,
        a (slotGroupIndex s j) (slotHitIndex c s t) * f (slotGroupIndex s j) s j t := by
  refine Eq.trans ?_ (slot_group_sum c (fun s j t => f (slotGroupIndex s j) s j t) a)
  refine sum_congr rfl fun g _ => sum_congr rfl fun d _ => congrArg (a g d * ·) ?_
  unfold slotPart
  refine sum_congr rfl fun s _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  by_cases h : slotGroupIndex s j = g
  · simp only [h]
  · simp [h]

#print axioms slot_group_dependent

/-- A step retains only the part of the old y population that fits.
Compensate for the discarded part in the row coefficient so that the
scale on the continuation stays independent of the arrival count. -/
def slotMenuRow (S q c : ℕ) (w : Paired.Window) (a : ℕ → ℕ → ℕ)
    (price : ℕ → ℕ → ℕ → ℕ → ℕ) (g d : ℕ) :=
  let r := min w.y (q-w.x-c)
  price g d w.tx (if r = 0 then 0 else w.ty) * a g 2 ^ w.x * a g 3 ^ r * S^(w.y-r)

theorem slot_menu_step (S q c s : ℕ) (w : Paired.Window) (j : Bool) (t : Fin 4)
    (a : ℕ → ℕ → ℕ) (price : ℕ → ℕ → ℕ → ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel)
    (hf : ∀ (b : Bool) (v : Paired.Window),
      F b true v = price (slotGroupIndex v.k b) v.tx v.ty v.tz *
        a (slotGroupIndex v.k b) 0 ^ v.k * a (slotGroupIndex v.k b) 1 ^ v.x *
        a (slotGroupIndex v.k b) 2 ^ v.y * a (slotGroupIndex v.k b) 3 ^ v.z *
        S^(q-v.k-v.x-v.y-v.z))
    (hs : s ≤ c) (hc : w.x+c ≤ q) :
    S^(w.x+w.y) * F j true (Paired.Duty.fullStep w q c s (slotHitIndex c s t)) =
      slotMenuRow S q c w a price (slotGroupIndex s j) (slotHitIndex c s t) *
        a (slotGroupIndex s j) 0 ^ s * a (slotGroupIndex s j) 1 ^ (c-s) * S^(q-c) := by
  let r := min w.y (q-w.x-c)
  have ex : w.x+w.y+(q-s-(c-s)-w.x-r) = w.y-r+(q-c) := by unfold r; omega
  have pow : S^(w.x+w.y) * S^(q-s-(c-s)-w.x-r) = S^(w.y-r) * S^(q-c) := by
    rw [← pow_add, ← pow_add, ex]
  unfold r at pow
  rw [hf]
  simp only [Paired.Duty.fullStep, slotMenuRow]
  rw [← Nat.mul_assoc, Nat.mul_right_comm (S^(w.x+w.y)), pow]
  ring

#print axioms slot_menu_step

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
