import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
The potential of the HT3 first pass (docs/reduction/HT3FirstPassWalk2752.md).

Frames are heap indices: the root is 1, joins are `2 ≤ j < 412` and tips are `412 ≤ j < 824`.
`cap j` is the record capacity of `generators/ht3_image_2752.py` `ROWS[3]`.

* `phi c st` : unused records weighted by `recW` plus unused STEPs weighted by `stepW`.
* `phi_record` : one more record at a nonroot frame below capacity lowers `phi` by `recW j`.
* `phi_step` : one more STEP at a join or the root below its bound lowers `phi` by `stepW j`.
* `phi_le` : `phi c st ≤ phiMax` for all counts, and `phiMax = 1342930208`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk

/-- `ROWS[3]` of the generator: frames below `upper` have capacity `t`. -/
def cap (j : Nat) : Nat :=
  if j < 2 then 1 else if j < 4 then 7183 else if j < 8 then 1492 else if j < 16 then 543
  else if j < 32 then 263 else if j < 64 then 180 else if j < 128 then 144
  else if j < 206 then 140 else if j < 256 then 14 else if j < 412 then 13 else 5

/-- The charge per record: insertion, its twin scan and one descent chain. -/
def recW (j : Nat) : Nat := 7 * cap j + 435

/-- The STEP bound of a join: two draws per child record, plus the last exhausting draw. -/
def stepCap (j : Nat) : Nat := 2 * cap (2 * j) + 1

/-- The charge per STEP: a partner scan of the other child, the advance and the reseek. -/
def stepW (j : Nat) : Nat := 4 * cap (2 * j) + 40

def nodes : Finset Nat := Finset.Ico 2 824
def joins : Finset Nat := Finset.Ico 1 412

def phi (c st : Nat → Nat) : Nat :=
  (∑ j ∈ nodes, (cap j - c j) * recW j) + ∑ j ∈ joins, (stepCap j - st j) * stepW j

theorem sum_update (s : Finset Nat) (f : Nat → Nat → Nat) (c : Nat → Nat) {j : Nat} (hj : j ∈ s)
    (v : Nat) :
    (∑ i ∈ s, f i (Function.update c j v i)) + f j (c j) = (∑ i ∈ s, f i (c i)) + f j v := by
  rw [← Finset.add_sum_erase s _ hj, ← Finset.add_sum_erase s (fun i => f i (c i)) hj]
  have rest : ∑ i ∈ s.erase j, f i (Function.update c j v i) = ∑ i ∈ s.erase j, f i (c i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self, rest]
  omega

theorem phi_record (c st : Nat → Nat) {j : Nat} (lo : 2 ≤ j) (hi : j < 824) (room : c j < cap j) :
    phi (Function.update c j (c j + 1)) st + recW j = phi c st := by
  have mem : j ∈ nodes := Finset.mem_Ico.mpr ⟨lo, hi⟩
  have e := sum_update nodes (fun i x => (cap i - x) * recW i) c mem (c j + 1)
  have split : (cap j - c j) * recW j = (cap j - (c j + 1)) * recW j + recW j := by
    rw [show cap j - c j = (cap j - (c j + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
  unfold phi
  omega

theorem phi_step (c st : Nat → Nat) {j : Nat} (lo : 1 ≤ j) (hi : j < 412)
    (room : st j < stepCap j) :
    phi c (Function.update st j (st j + 1)) + stepW j = phi c st := by
  have mem : j ∈ joins := Finset.mem_Ico.mpr ⟨lo, hi⟩
  have e := sum_update joins (fun i x => (stepCap i - x) * stepW i) st mem (st j + 1)
  have split : (stepCap j - st j) * stepW j = (stepCap j - (st j + 1)) * stepW j + stepW j := by
    rw [show stepCap j - st j = (stepCap j - (st j + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
  unfold phi
  omega

def phiMax : Nat := (∑ j ∈ nodes, cap j * recW j) + ∑ j ∈ joins, stepCap j * stepW j

theorem phi_le (c st : Nat → Nat) : phi c st ≤ phiMax := by
  unfold phi phiMax
  exact Nat.add_le_add
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem phiMax_eq : phiMax = 1342930208 := by decide +kernel

#print axioms sum_update
#print axioms phi_record
#print axioms phi_step
#print axioms phi_le
#print axioms phiMax_eq

end Alias29.U2752.SignerLog.HT3Walk
