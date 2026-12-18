import RootInactiveOwner
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInactive
open ShrincsGolfCandidate.CodeW Finset _root_.Short2755.Primary.Grid.Join.Measure Windows Credit Coverage Shared
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000
noncomputable section

def tier (j : Fin 53) := if j.val < 10 then 0 else if j.val < 25 then 1 else 2
def q (j : Fin 53) :=
  if j.val < 9 then j.val+1 else if j.val=9 then 28
  else if j.val<24 then j.val-9 else if j.val=24 then 28 else j.val-24
def cell (j : Fin 53) := (tier j,q j)
theorem partition : ((List.finRange 53).map cell ++
    (List.finRange 31).map (fun i => (layer i,load i))).Perm
    ((List.range 3).flatMap fun k => (List.range 28).map fun r => (k,r+1)) := by
  decide +kernel

def weight (w : Row) (j : Fin 53) : ℚ :=
  (npos (tier j) : ℚ) * @Second.wy (Cap.rowData w) 1 (tier j) (q j) / 2^120
theorem weightNN (w : Row) (j : Fin 53) : 0 ≤ weight w j := by
  unfold weight
  positivity
def cost (j : Fin 53) (k : ℕ) :=
  scale * ((slot (tier j) : ℚ)/Zm) * (Rare.fast (q j) k * (9/4096 : ℚ)^k)
def charge (w : Row) (k : ℕ) := ∑ j, weight w j * cost j k
theorem allowance (w : Row) (hw : w ∈ tightTable) :
    charge w 17 ≤ 1/10^9 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

abbrev Hs (j : Fin 53) := Fin (q j) → Choice
def obs (j : Fin 53) (H : Hs j) := RootPrice.amount (tier j) H
def endAt (j : Fin 53) (t : Choice) := RootPrice.ownerAt (16*2^tier j) t 14
theorem cap (j : Fin 53) (r : ℕ) :
    umean Choice (fun t => if endAt j t = r then 1 else 0) ≤ 9/4096 :=
  bound _ (by unfold tier; split_ifs <;> norm_num) r
def keep (i : Fin 53) (k : ℕ) (H : Hs i) (t : Choice) :=
  if k ≤ (Rare.hits (endAt i) (endAt i t) H).card then 0 else RootPrice.score (tier i) H t

def dropCost (i : Fin 53) (k : ℕ) (H : Hs i) (t : Choice) :=
  if k ≤ (Rare.hits (endAt i) (endAt i t) H).card then RootPrice.score (tier i) H t else 0

theorem perTarget (i : Fin 53) (k : ℕ) (t : Choice) :
    umean (Hs i) (fun H => dropCost i k H t) ≤ cost i k := by
  unfold cost
  rw [← Rare.fastEq]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Rare.tail (q:=q i) (endAt i) (endAt i t) k (cap i _))
    (show 0 ≤ scale * ((slot (tier i) : ℚ)/Zm) from mul_nonneg scale_pos.le (by positivity)))
  rw [←umean_mul_left]
  apply umean_mono
  intro H
  unfold dropCost RootPrice.score
  have := scale_pos
  split_ifs <;> simp; positivity

def trimmed (i : Fin 53) (k : ℕ) (H : Hs i) := umean Choice (keep i k H)
theorem reduce (g : ℚ → ℚ) (inc : ∀ x y, 0 ≤ y → g (x+y) ≤ g x+y)
    (i : Fin 53) (k : ℕ) :
    umean (Hs i) (fun H => g (obs i H)) ≤
      umean (Hs i) (fun H => g (trimmed i k H)) + cost i k := by
  have step (H : Hs i) :
      g (obs i H) ≤ g (trimmed i k H) + umean Choice (dropCost i k H) := by
    have eq : obs i H = trimmed i k H + umean Choice (dropCost i k H) := by
      unfold trimmed
      rw [←umean_add]
      apply umean_congr
      intro t
      unfold keep dropCost
      split <;> simp
    rw [eq]
    exact inc _ _ (umean_nonneg (fun t => by
      unfold dropCost
      split
      · exact RootPrice.nn _ _ _
      · exact le_rfl))
  apply (umean_mono step).trans
  rw [umean_add]
  apply add_le_add le_rfl
  have swap : umean (Hs i) (fun H => umean Choice (dropCost i k H)) =
      umean Choice (fun t => umean (Hs i) (fun H => dropCost i k H t)) := by
    unfold umean
    rw [←sum_div,←sum_div,sum_comm,div_right_comm]
  rw [swap]
  exact (umean_mono (perTarget i k)).trans (umean_const Choice (cost i k)).le

def amount (w : Row) (g : ℚ → ℚ) :=
  ∑ j, weight w j * umean (Hs j) (fun H => g (obs j H))
def kept (w : Row) (g : ℚ → ℚ) :=
  ∑ j, weight w j * umean (Hs j) (fun H => g (trimmed j 17 H))

theorem cut (w : Row) (hw : w ∈ tightTable) (g : ℚ → ℚ)
    (inc : ∀ x y, 0 ≤ y → g (x+y) ≤ g x+y) :
    amount w g ≤ kept w g + 1/10^9 := by
  apply le_trans _ (add_le_add le_rfl (allowance w hw))
  unfold kept charge
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (reduce g inc j 17) (weightNN w j)
#print axioms partition
#print axioms cut
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInactive
