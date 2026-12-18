import Uniform2754OutsideTripleInteriorGuard
import Uniform2754OutsideTripleInteriorFuturePrice
import Uniform2754OutsideTripleInteriorFutureLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
open Finset Contacts Batch Tensor Paths Function Window Interior
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable {k : Fin 3} {r : Ticket} {n j : ℕ}

theorem lateGuard (hj : 24 ≤ j) (up : j ≤ 27) (hn : n ≤ 28) :
    avg (marked k j r : Bucket n → ℚ) ≤ chainFee n (slope n) 0 0 0 *
      avg (fun a => Masks.ind (guardEvent k n a r)) := by
  let W := (taken k r : Bucket n → ℚ)
  have nn : ∀ a,0 ≤ W a := fun _ => indNN _
  have rate := localRate (k:=k) (t:=j) (r:=r) (by omega) up nn takenSame
  let P : InteriorBudget k j r W (fun d e => (mult e:ℚ) * slope n d) :=
    { C := fun L => mass W (seen k j r L)
      base := fun _ => le_rfl
      row := by
        intro S L ok e he
        apply le_trans (sum_le_sum fun i hi => localized ok hi (rate i e he))
        rw [sum_const,nsmul_eq_mul,left n ok]
        unfold Interior.slope
        exact le_of_eq (by ring) }
  have lim := interiorBill P (chainTable hn (slopeNN n)) (by omega) hn nn
  have eq : mass W (seen k j r []) = ∑ a : Bucket n,Masks.ind (guardEvent k n a r) := by
    simp only [mass,seen,List.not_mem_nil,false_implies,implies_true,if_true]
    apply sum_congr rfl
    intro a _
    unfold W taken
    rw [serves_iff]
  unfold avg
  rw [←mul_div_assoc,←eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact lim

#print axioms lateGuard
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
