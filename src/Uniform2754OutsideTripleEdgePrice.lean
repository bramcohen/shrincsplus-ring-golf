import Uniform2754OutsideTripleEdgeBound
import Uniform2754OutsideTripleEdgeWindow
import Uniform2754OutsideTripleResidualSplit
import Uniform2754OutsideTripleMajorGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Contacts Batch Tensor Repair Paths Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096

def front (n : ℕ) : ℚ := (value 0:ℚ) * (ratio^(forecastG n) * deplete n) / base
def factor (n : ℕ) : ℚ := (678/1000000 + 2*n/2047) * front n

theorem guarded (k : Fin 3) (n : ℕ) (r : Ticket) :
    avg (fixedW k r : Bucket n → ℚ) ≤ front n * avg (fun a => Masks.ind (guardEvent k n a r)) := by
  let W (a : Bucket n) := Masks.ind (serves k r (tag k ∘ a))
  have nn : ∀ a, 0 ≤ W a := fun _ => indNN _
  have u : mass W (need k r univ [] 0 (forecastG n)) = ∑ a : Bucket n,fixedW k r a := by
    unfold mass
    apply sum_congr rfl
    intro a _
    by_cases h : Chain k r a univ 0 (forecastG n) <;> simp [h,W,fixedW,need,realizes,Masks.ind]
  have guard : (∑ a,W a) = ∑ a : Bucket n,Masks.ind (guardEvent k n a r) := by
    apply sum_congr rfl
    intro a _
    unfold W
    rw [serves_iff]
  have lim := continued (k:=k) (r:=r) nn
    (fun ok => history (Repair.terminal k (t:=0) (by decide) r)
      (fun z => Masks.ind (serves k r z)) (fun _ => indNN _) ok)
    0 (forecastG n) (by decide) .start
  rw [u,guard,card_univ,Fintype.card_fin,List.length_nil,pow_zero,mul_one] at lim
  unfold avg front
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num [base] : (0:ℚ)<base),mul_comm _ (base:ℚ)]
  simpa only [mul_assoc] using lim

theorem cost (k : Fin 3) (n : ℕ) (hn : n ≤ 28) :
    occurrenceCost (deepAt 0) k n ≤ factor n * (Load.unitCap k * guardOnly n) := by
  have b (r : Ticket) : (avg fun a => Masks.ind (deepAt 0 k n a r)) ≤
      factor n * avg (fun a => Masks.ind (guardEvent k n a r)) := by
    rw [factor,mul_assoc]
    exact (fixedMean hn r).trans (mul_le_mul_of_nonneg_left (guarded k n r) (by positivity))
  have h : occurrenceCost (deepAt 0) k n ≤ factor n * occurrenceCost guardEvent k n := by
    rw [occurrenceCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
      (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),
      mul_left_comm (factor n),Paired.swapAvg,Paired.swapAvg
        (fun a r => Masks.ind (guardEvent k n a r)),←avgTimes (factor n)]
    exact mul_le_mul_of_nonneg_left (avgMono b) (Load.capPos _)
  have nn : 0 ≤ factor n := by
    have pos := zero_le_one.trans (depOne n)
    unfold factor front ratio
    positivity
  exact h.trans (mul_le_mul_of_nonneg_left (pureGuard k n) nn)

def first : Rates := fun k i => if 3 ≤ i.val+1 ∧ Major.threshold k.val 0 ≤ i.val+1
    then factor (i.val+1) * (Load.unitCap k * guardOnly (i.val+1)) else 0

theorem numeric : tableCost first ≤ 9199/10^9 := by decide +kernel

theorem checked : tableCost (edgeRow 0) ≤ 9199/10^9 := by
  apply le_trans _ numeric
  apply tableMono
  intro k i
  have ok : edge 0 := Or.inl rfl
  by_cases h : 3 ≤ i.val+1
  · by_cases t : Major.threshold k.val 0 ≤ i.val+1
    · simp only [edgeRow,first,ok,h,t,true_and,if_true]
      exact cost k (i.val+1) (by omega)
    simp only [edgeRow,first,ok,h,t,true_and,if_false,if_true]
    exact (Major.zero (j:=0) (k:=k) (not_le.mp t)).le
  simp [edgeRow,first,h]

def late : ℚ := ∑ j : Fin 44,
  if 32 ≤ j.val then smallBill (occurrenceCost (deepAt j.val)) else 0

theorem edgeSplit : outsideEdge = tableCost (edgeRow 0) + late := by
  unfold outsideEdge late
  have single : (∑ j : Fin 44, if j=0 then tableCost (edgeRow j) else 0) = tableCost (edgeRow 0) := by simp
  rw [←single,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j=0
  · subst j; simp
  have ne : j.val ≠ 0 := fun eq => h (Fin.ext eq)
  rw [if_neg h,zero_add]
  by_cases t : 32 ≤ j.val
  · rw [if_pos t]
    have ed : edge j := Or.inr t
    unfold smallBill
    apply congrArg tableCost
    funext k i
    by_cases b : 3 ≤ i.val+1
    · simp [edgeRow,ed,b]
    have u : Major.threshold k.val j.val = 3 := by
      unfold Major.threshold
      split <;> omega
    have no : occurrenceCost (deepAt j.val) k (i.val+1) = 0 := Major.zero (by omega)
    simp [edgeRow,b,no]
  have none : ¬edge j := by unfold edge; omega
  simp [tableCost,edgeRow,none,t]

theorem edgeBound : outsideEdge ≤ 9199/10^9 + late := by
  rw [edgeSplit]
  exact add_le_add checked le_rfl

#print axioms checked
#print axioms edgeBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
