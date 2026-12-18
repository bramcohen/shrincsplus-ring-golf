import Uniform2754ChainMomentEnvelope
import Uniform2754ChainRepairGapRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
theorem paidWeights (m M r R : Fin n → ℚ)
    (nn : ∀ i,0 ≤ m i) (pr : ∀ i,0 ≤ r i)
    (plain : ∀ i,m i ≤ M i) (paid : ∀ i,m i*r i ≤ M i*R i) (b : ℕ) :
    (∏ i,m i)*orderedCost univ r b ≤ (∏ i,M i)*orderedCost univ R b := by
  rw [orderedCost,orderedCost,mul_left_comm,mul_left_comm (∏ i,M i)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [subsetCost,subsetCost,mul_sum,mul_sum]
  refine sum_le_sum fun t _ => ?_
  have expr (a f : Fin n → ℚ) :
      (∏ i,a i)*(∏ i∈t,f i) = ∏ i,a i*(if i∈t then f i else 1) := by
    rw [prod_mul_distrib,←prod_filter,show univ.filter (fun i => i∈t)=t by ext;simp]
  rw [expr,expr]
  refine prod_le_prod ?_ ?_
  · intro i _
    exact mul_nonneg (nn _) (by split;exact pr i;exact zero_le_one)
  intro i _
  split
  · exact paid i
  simpa using plain i

theorem massBound (m M r R : Fin n → ℚ)
    (nn : ∀ i,0 ≤ m i) (pr : ∀ i,0 ≤ r i)
    (plain : ∀ i,m i ≤ M i) (paid : ∀ i,m i*r i ≤ M i*R i)
    {high mid recent : ℕ}
    (pos : ∀ i,0 ≤ R i) (top : ∀ i,R i ≤ 8)
    (four : (univ.filter fun a => 4 < R a).card ≤ high)
    (two : (univ.filter fun a => 2 < R a).card ≤ high+mid)
    (one : (univ.filter fun a => 1 < R a).card ≤ recent)
    (b : ℕ) (g : ℚ) (h : 0 ≤ g) :
    (∏ i,m i)*orderedCost univ (fun a => r a*g) b ≤
      (∏ i,M i)*Envelope.coeff n (Envelope.rates high mid recent) b*g^b := by
  rw [scaleProd,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h b)
  refine (paidWeights m M r R nn pr plain paid b).trans ?_
  have u := Envelope.major univ R (fun a _ => pos a) (fun a _ => top a) four two one b
  rw [card_univ,Fintype.card_fin] at u
  exact mul_le_mul_of_nonneg_left u (prod_nonneg fun i _ => (nn i).trans (plain i))
#print axioms massBound
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

