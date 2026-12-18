import RootResidualGate
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light.Residual
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000

theorem marginal {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    price (x+y) ≤ price x + y*(x+y)/(2*d .equal) := by
  have hd := (repricing .equal).1
  apply (RootBudget.combine hx hy).trans
  have b := optimal (le_refl y)
  rw [sub_self,zero_add] at b
  apply (add_le_add (add_le_add le_rfl b) le_rfl).trans
  field_simp
  nlinarith only [sq_nonneg y]

variable (i : Fin 31) (B : Fin (load i) → Path)

def limitSum (s : Finset Path) := (∑ p ∈ s, cap i B p)/(2^50:ℚ)
def fitsGate (s : Finset Path) := limitSum i B s ≤ 3/1000

theorem aggregate (p : Path) :
    umean (Draw i) (fun x => chunk i B x.1 x.2 p * observed i B x) ≤
      cap i B p * mass i B := by
  have w (x : Draw i) : observed i B x = (∑ t, chunk i B x.1 x.2 t)/(2^50:ℚ) := by
    rcases x with ⟨r,a⟩
    rw [whole i B r a,umean,routes]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [← routeMean,funext w]
  simp only [div_eq_mul_inv,←mul_assoc,umean_mul_right,mul_sum,umean_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun t _ => pair i B p t

theorem cross (s : Finset Path) :
    umean (Draw i) (fun x => strip i B s x * observed i B x) ≤
      limitSum i B s * mass i B := by
  unfold strip limitSum
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,umean_mul_right,sum_mul,umean_sum]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (aggregate i B p) (by positivity)

theorem prune (s : Finset Path) (h : fitsGate i B s) :
    umean (Draw i) (fun x => price (observed i B x)) ≤
      umean (Draw i) (fun x => price (remaining i B s x)) + penalty * mass i B := by
  have hd := (repricing .equal).1
  have temp (x : Draw i) : price (observed i B x) ≤ price (remaining i B s x) +
      strip i B s x * observed i B x / (2*d .equal) := by
    have hf := Light.floor i B s x
    have g := marginal (sub_nonneg.mpr hf.2.1) hf.1
    rw [sub_add_cancel] at g
    exact g
  apply (umean_mono temp).trans
  rw [umean_add]
  apply add_le_add le_rfl
  unfold penalty
  rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,umean_mul_right]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have m : 0 ≤ mass i B := by
    rw [←routeMean]
    exact umean_nonneg fun x => (Light.floor i B ∅ x).1.trans (Light.floor i B ∅ x).2.1
  exact (cross i B s).trans (mul_le_mul_of_nonneg_right h m)
theorem budget (S : picks) (w : Row) (h : ∀ j v, fitsGate j v (S j v)) :
    Ledger.total w price ≤ rest S w + penalty * Ledger.total w id := by
  rw [activeMean,mul_sum]
  unfold rest
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [byRoute,mul_left_comm penalty,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg w j)
  rw [←umean_mul_left,←umean_add]
  exact umean_mono fun v => prune j v (S j v) (h j v)

theorem margin (S : picks) (w : Row) (h : ∀ j v, fitsGate j v (S j v))
    (z : ℚ) (hz : 0 ≤ z)
    (first : Ledger.total w id + z ≤ Flex.ratio * (part true w).m) :
    Ledger.total w price ≤ rest S w + (975/1000000) * (part true w).m := by
  have p : 0 ≤ penalty := by decide +kernel
  have e : penalty * Flex.ratio ≤ 975/1000000 := by decide +kernel
  have nn : 0 ≤ Ledger.total w id :=
    sum_nonneg fun j _ => mul_nonneg (Cells.nonneg w j)
      (umean_nonneg (fun H => umean_nonneg (RootPrice.nn _ _)))
  have a := (le_add_of_nonneg_right hz).trans first
  have m : 0 ≤ (part true w).m :=
    nonneg_of_mul_nonneg_right (nn.trans a) (by decide +kernel : 0 < Flex.ratio)
  apply (budget S w h).trans
  have k := mul_le_mul_of_nonneg_left a p
  rw [←mul_assoc] at k
  exact add_le_add le_rfl (k.trans (mul_le_mul_of_nonneg_right e m))
#print axioms margin
def checked (S : picks) : picks := fun i B =>
  if fitsGate i B (S i B) then S i B else ∅

theorem valid (S : picks) : ∀ i B, fitsGate i B (checked S i B) := by
  intro i B
  unfold checked
  split
  · assumption
  · norm_num [fitsGate,limitSum]

def pruned (S : picks) (w : Row) :=
  ∑ i, Cells.weight w i * umean (Fin (load i) → Path) (fun B =>
    RootIndividual.best (partialMean i B (checked S i B)) (partialSquare i B (checked S i B)))

theorem finish (S : picks) (w : Row) (z : ℚ) (hz : 0 ≤ z)
    (first : Ledger.total w id + z ≤ Flex.ratio * (part true w).m) :
    Ledger.total w price ≤ pruned S w + (975/1000000) * (part true w).m := by
  apply (margin (checked S) w (valid S) z hz first).trans
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (umean_mono (fun B => localBill i B (checked S i B))) (Cells.nonneg w i)
#print axioms finish
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light.Residual
