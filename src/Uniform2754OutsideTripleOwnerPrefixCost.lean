import Uniform2754OutsideTripleOwnerContract
import Uniform2754OutsideTripleInteriorTrafficRate
import Uniform2754OutsideTripleInteriorTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000
variable {n j : ℕ} {k : Fin 3} {r : Ticket}

theorem priceSum {C : Finset (Sheet n j)} (tight : ∀ s∈C,s.D.Tight j s.T)
    (X : Bucket n → ℚ) (nn : ∀ a,0 ≤ X a) :
    (∑ s ∈ C,s.D.factor s.T * ∑ a,s.D.weight k r a * X a) ≤
      ∑ a,multiplier j k r a * X a := by
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (contract tight a) (nn a)

theorem orderSum (hj : j≤27) (hn : n≤28) (v : Names n) :
    (∑ a,Masks.ind (pins j k a r v)) ≤
      ∑ a,multiplier j k r a * booked k j r v a := by
  obtain ⟨C,ok,tight⟩ := tightBook (n:=n) k r hj
  exact (orders ok hj hn v).trans (priceSum tight _ fun _ => indNN _)

theorem residualSum (hj : j≤27) (hn : n≤28) :
    (∑ a,Masks.ind (rest j k n a r)) ≤
      Narrow.multiplier n j * ∑ a : Bucket n,multiplier j k r a * taken k r a := by
  obtain ⟨C,ok,tight⟩ := tightBook (n:=n) k r hj
  have each (s : Sheet n j) (hs : s ∈ C) :
      mass (s.D.weight k r) (fun a => rest j k n a r ∧ ∀ t∈s.T,repair t k n a r) ≤
      Narrow.multiplier n j * (s.D.factor s.T * ∑ a,s.D.weight k r a * taken k r a) := by
    have e := s.D.scheduledGroups _ (s.D.factorNN s.T) (s.D.supported k r) (tight s hs)
      (Narrow.checked n j) (s.D.bound (s.D.supported k r) s.T s.sorted s.pre hj hn) s.pre hj hn
    rw [Narrow.root,mul_left_comm] at e
    exact e
  refine (collectSheets ok _ (fun _ h => h.1)).trans ((sum_le_sum each).trans ?_)
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left (priceSum tight _ fun _ => indNN _)
  rw [←Narrow.root]
  exact (Narrow.checked n j).nn _ _ _

def pinValue (j : ℕ) (k : Fin 3) (v : Names n) :=
  interiorMean k n fun r => ∑ a,multiplier j k r a * booked k j r v a

def guardValue (j : ℕ) (k : Fin 3) (n : ℕ) :=
  interiorMean k n fun r => ∑ a : Bucket n,multiplier j k r a * taken k r a

theorem pinValueBound (hj : j≤27) (hn : n≤28) (v : Names n) :
    pinCost j k v ≤ pinValue j k v := by
  have eq : pinCost j k v = interiorMean k n (fun r => ∑ a,Masks.ind (pins j k a r v)) := by
    simp only [pinCost,interiorMean,avg,←mul_sum,←sum_div]
    rw [sum_comm]
  rw [eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun _ => orderSum hj hn v) (Load.capPos _)) (Nat.cast_nonneg _)

theorem guardValueBound (hj : j≤27) (hn : n≤28) :
    occurrenceCost (rest j) k n ≤ Narrow.multiplier n j * guardValue j k n := by
  rw [interiorSwap]
  unfold guardValue interiorMean
  rw [←mul_div_assoc,mul_left_comm (Narrow.multiplier n j),←avgTimes (Narrow.multiplier n j)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun r => ?_) (Load.capPos _)) (Nat.cast_nonneg _)
  simpa only [mass,Masks.ind] using residualSum (k:=k) (r:=r) hj hn

#print axioms pinValueBound
#print axioms guardValueBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
