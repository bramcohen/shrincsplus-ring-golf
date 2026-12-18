import RootRouteAvgLight
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000

theorem smallMarginal {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : y ≤ 3/1000) :
    price (x+y) ≤ price x + (3/1000)/(2*d .equal)*(x+y) := by
  have hd := (repricing .equal).1
  apply (RootBudget.combine hx hy).trans
  have b := optimal (le_refl y)
  rw [sub_self,zero_add] at b
  apply (add_le_add (add_le_add le_rfl b) le_rfl).trans
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hc (add_nonneg hx hy),sq_nonneg y]
  
variable (i : Fin 31) (B : Fin (load i) → Path)
def bound (s : Finset Path) :=
  unitMass i * (∑ p ∈ s, factorBound i B p) / (2^50:ℚ)
def admissible (s : Finset Path) := bound i B s ≤ 3/1000
def strip (s : Finset Path) (x : Draw i) :=
  (∑ p ∈ s, chunk i B x.1 x.2 p) / (2^50:ℚ)
def remaining (s : Finset Path) (x : Draw i) :=
  observed i B x - strip i B s x

theorem floor (s : Finset Path) (x : Draw i) :
    0 ≤ strip i B s x ∧ strip i B s x ≤ observed i B x ∧ strip i B s x ≤ bound i B s := by
  have n (p : Path) := (chunkBound i B x.1 x.2 p).1
  rcases x with ⟨r,a⟩
  refine ⟨div_nonneg (sum_nonneg fun p _ => n p) (by positivity),?_,?_⟩
  · rw [whole i B r a,umean,routes]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => n p)) (by positivity)
  · unfold bound strip
    rw [mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => (chunkBound i B r a p).2) (by positivity)

def penalty := (3/1000)/(2*d .equal)

theorem prune (s : Finset Path) (h : admissible i B s) :
    umean (Draw i) (fun x => price (observed i B x)) ≤
      umean (Draw i) (fun x => price (remaining i B s x)) + penalty * mass i B := by
  rw [← routeMean,←umean_mul_left,←umean_add]
  apply umean_mono
  intro x
  have hf := floor i B s x
  have g := smallMarginal (sub_nonneg.mpr hf.2.1) hf.1 (hf.2.2.trans h)
  rw [sub_add_cancel] at g
  exact g

def picks := ∀ (i : Fin 31), (Fin (load i) → Path) → Finset Path
def rest (S : picks) (w : Row) :=
  ∑ j, Cells.weight w j * umean (Fin (load j) → Path) (fun v =>
    umean (Draw j) (fun x => price (remaining j v (S j v) x)))

theorem budget (S : picks) (w : Row) (h : ∀ j v, admissible j v (S j v)) :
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

theorem margin (S : picks) (w : Row) (h : ∀ j v, admissible j v (S j v))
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
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light
