import Uniform2754OutsideTripleEdgeVisitSplit
import Uniform2754OutsideTripleInteriorTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

theorem priceNN (o : Site) (l : Trace) : 0 ≤ price o l := by
  induction l with
  | nil => simp [price]
  | cons p l ih => exact mul_nonneg (by unfold fee; positivity) ih

theorem feeUpper (s : Site) {m : ℕ} (h : 11 ≤ m) (z : Site) : fee s m z ≤ 1/2048 := by
  rw [fee,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have a := (Nat.mul_le_mul_right (2^11) (fiberCap s.val m z.val)).trans (ceilingPower h le_rfl)
  change (fiber s.val m z.val).card * 2048 ≤ 2^m at a
  exact_mod_cast a

theorem terminalRate (k : Fin 3) (l : Trace) (u : time l ≤ 33) (z : Site) :
    routeFee k ((44,z)::l) ≤ 1/2048 * routeFee k l := by
  unfold routeFee
  rw [←avgTimes]
  apply avgMono
  intro o
  rw [price]
  exact mul_le_mul_of_nonneg_right (feeUpper _ (by omega) _) (priceNN _ _)

theorem floorRate (k : Fin 3) (z : Site) :
    1/(2049+1/4096) ≤ routeFee k [(44,z)] := by
  rw [←pureRoute k (show valid [(44,z)] from ⟨by decide,by decide,True.intro⟩)]
  have q := Repair.Interior.terminal_lower k z
  simp only [probability,avg,seen,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,Masks.ind,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have pos : 0 < (Fintype.card Ticket:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ pos,div_mul_eq_mul_div,one_mul]
  exact q

def inflation (l : Trace) : ℚ := if l=[] then 1 else (2049+1/4096)/2048

theorem conditionalSite (k : Fin 3) (l : Trace) (u : time l ≤ 33) (z : Site) :
    routeFee k ((44,z)::l) ≤ inflation l * routeFee k l * routeFee k [(44,z)] := by
  by_cases nil : l=[]
  · subst l; simp [inflation,routeFee,price,avgConst]
  have nn : 0 ≤ routeFee k l := by
    unfold routeFee avg
    exact div_nonneg (sum_nonneg fun _ _ => priceNN _ _) (Nat.cast_nonneg _)
  rw [inflation,if_neg nil]
  refine (terminalRate k l u z).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (floorRate k z) (by positivity))
  exact le_of_eq (by ring)

def charge (k : Fin 3) (l : Trace) (g : Vector11 → Prop) :=
  inflation l * routeFee k l * probability g

theorem localBound (k : Fin 3) {l : Trace} (e : valid l) (ht : time l ≤ 33)
    (g : Vector11 → Prop) (z : Tensor.Terminal) :
    localCost k (order k l g) z ≤ charge k l g * baseCost k z := by
  have empty : baseCost k z = localCost k (seen k []) z := by simp [baseCost,localCost,seen,Masks.ind]
  rw [splitRank k e (by omega),pinned k e (by omega),empty,pinned k (show valid [] from True.intro)
    (by decide)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (conditionalSite k l ht z.1)
    (colRate_nonneg k _)) (probNN g)) ?_
  unfold charge
  exact le_of_eq (by ring)

#print axioms localBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
