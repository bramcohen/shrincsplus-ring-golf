import Alias29ContactsPairCapSites
import Alias29ContactsPairInnerBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

def laterCost (f : ℕ → ℚ) : List ℕ → ℕ → ℚ
  | [],r => f r
  | j::L,r => let p := 6*(j:ℚ)/2048
              (1-p)*laterCost f L r + p*laterCost f L (r+1)

theorem laterMono {f g : ℕ → ℚ} (z : ∀ j, f j ≤ g j)
    (L : List ℕ) (ok : ∀ j ∈ L, j≤16) (r : ℕ) : laterCost f L r ≤ laterCost g L r := by
  induction L generalizing r with
  | nil => exact z r
  | cons j L ih =>
    have h : (j:ℚ) ≤ 16 := by exact_mod_cast ok j (by simp)
    have e : ∀ a∈L,a≤16 := fun a t => ok a (List.mem_cons_of_mem j t)
    rw [laterCost,laterCost]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih e r) (by linarith))
      (mul_le_mul_of_nonneg_left (ih e (r+1)) (by positivity))

def cellExtra (i d : Bool) (t : Column) (m : Masks.Mask) :=
  if i then fixedAvoid d false t m else 1
def startCell (k : ℕ) (i d : Bool) (r : ℕ) :=
  if i then innerCell k r d else firstCond k r

theorem markedLoop (k : ℕ) (i d : Bool) (L : List ℕ) (r : ℕ) :
    laterCost (startCell k i d) L r =
    ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
      ((PhysicalRanks.price (oneKey t m) 1 0 ^ k *
        PhysicalRanks.price (oneKey t m) 0 (1/6) ^ r) *
        (L.map (sideValue (oneKey t m))).prod * cellExtra i d t m) := by
  induction L generalizing r with
  | nil =>
    cases i <;> simp [laterCost,startCell,firstCond,innerCell,cellExtra]
  | cons j L ih =>
    have a (x : HitKey) : sideValue x j = (6*(j:ℚ)/2048)*PhysicalRanks.price x 0 (1/6) +
        (1-6*(j:ℚ)/2048) := by unfold sideValue PhysicalRanks.price;ring
    rw [laterCost,ih,ih,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro m _
    rw [List.map_cons,List.prod_cons,a,pow_succ]
    ring

theorem endLoop (q : ℕ) (w : Window) (v : validState w q) (i d : Bool) :
    terms q w i d = laterCost (startCell w.k i d) (endRates w q) 0 := by
  rw [markedLoop]
  simp only [terms,endRatesEq w q v,pow_zero,mul_one,cellExtra]
#print axioms endLoop
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
