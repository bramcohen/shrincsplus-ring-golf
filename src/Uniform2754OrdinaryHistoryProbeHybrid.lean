import Uniform2754OrdinaryHistoryProbeWeighted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (k : Fin 3) (j : ℕ) (r : Ticket)
theorem weightedMono {G F : Ticket → ℚ} (h : ∀ a,0 ≤ G a ∧ G a ≤ F a) (n : ℕ) (T : Finset Probe) :
    0 ≤ weightedSweep k j r G n T ∧ weightedSweep k j r G n T ≤ weightedSweep k j r F n T := by
  induction n generalizing T with
  | zero =>
    rw [weightedSweep,weightedSweep]
    exact ⟨by unfold Masks.ind;split <;> norm_num,le_rfl⟩
  | succ n ih =>
    rw [weightedSweep,weightedSweep]
    constructor
    · unfold avg
      apply div_nonneg _ (by positivity)
      exact sum_nonneg fun a _ => mul_nonneg (h a).1 (ih _).1
    apply avgMono
    intro a
    exact mul_le_mul (h a).2 (ih _).2 (ih _).1 ((h a).1.trans (h a).2)

structure Hybrid (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) extends MomentRule k j r b where
  T : Finset Probe
  specific : ∀ q ∈ T,selected j b q
  cost : Finset Probe → Factors
  exactFee : ∀ A ⊆ T,∀ a,F.amount k a * Masks.ind (noHits k j r a A) = (cost A).amount k a

variable {k : Fin 3} {j : ℕ} {r : Ticket} {b : Bool} (R : Hybrid k j r b)
def Hybrid.priceAll (n : ℕ) :=
  (∑ A ∈ R.T.powerset,(-1:ℚ)^A.card *
    (avg fun x => (R.cost A).tableStep 11 (startVertex k x))^n) / ∏ q ∈ R.U,R.W q

theorem Hybrid.row (n : ℕ) :
    probeSweep k j r b n (R.T ∪ R.U) ≤ R.priceAll n := by
  have lower : 1 ≤ ∏ q ∈ R.U,R.W q := one_le_prod R.unit
  rw [Hybrid.priceAll,le_div_iff₀ (lt_of_lt_of_le zero_lt_one lower),mul_comm]
  refine (compareMoment k j r b R.W R.U R.unit n R.T R.U (Subset.refl _)).trans ?_
  have h (a) : 0 ≤ rewarded k j r b R.W R.U a ∧ rewarded k j r b R.W R.U a ≤ R.F.amount k a := by
    refine ⟨?_,R.localPay _⟩
    unfold rewarded
    split
    · exact le_rfl
    exact prod_nonneg (fun q hq => by split;exact zero_le_one.trans (R.unit _ hq);exact zero_le_one)
  apply (weightedMono k j r h n R.T).2.trans_eq
  rw [weightedSigned]
  refine sum_congr rfl fun A hA => ?_
  rw [paidTerm,paidAverage,←Factors.dpPrice,←Factors.factorMean]
  simp_rw [R.exactFee A (mem_powerset.mp hA)]

theorem hybridUpper (S : ∀ b,Hybrid k j r b) (hj : j<44) (n : ℕ) :
    probeOrdinary k j r n ≤ ∑ b,(S b).priceAll n := by
  let s : Screen j := ⟨fun b => (S b).T ∪ (S b).U,
    fun b q h => (mem_union.mp h).elim ((S b).specific q) ((S b).legal q)⟩
  have h := Ledger.sound k j r (screened k j r s) n
  rw [screenStart k j r s n hj] at h
  exact h.trans (sum_le_sum (fun b _ => (S b).row n))

#print axioms hybridUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
