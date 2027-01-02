import Uniform2754HighSourceOrbitFraction
import Alias29WeightedSelection
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
section
open Finset Contacts Batch Rolling
open scoped Classical
section
theorem byFibers {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [Nonempty O]
    (count hits : I → ℕ) (reorder : O → I)
    (size : ∀ o, count (reorder o) ≤ Fintype.card O)
    (pos : ∀ i,0 < count i)
    (copies : ∀ i,(univ.filter (fun o => reorder o=i)).card ≤ hits i) :
    1 ≤ ∑ i,(hits i:ℚ)/count i := by
  have T : ∑ _ : O,(1:ℚ)/(Fintype.card O)=1 := by
    simp [div_eq_mul_inv,show (Fintype.card O:ℚ) ≠ 0 by positivity]
  rw [←T,←sum_fiberwise_of_maps_to (fun o (_ : o ∈ (univ : Finset O)) => mem_univ (reorder o))]
  apply sum_le_sum
  intro i _
  have sz (o : O) (m : o∈univ.filter (fun o => reorder o=i)) :
      (1:ℚ)/Fintype.card O ≤ 1/count i := by
    rw [←(mem_filter.mp m).2]
    exact one_div_le_one_div_of_le (by exact_mod_cast pos (reorder o)) (by exact_mod_cast size o)
  refine le_trans (sum_le_sum sz) ?_
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast copies i) (by positivity)
#print axioms byFibers
end

attribute [local instance] trails

def orders : (L : List Rolling.Step) → Trail L → Type
  | [],_ => Unit
  | S::L,r => Equiv.Perm (Fin ((S.menu r.1.1.val).get r.1.2.1).fresh) × orders L r.2

def enumerateOrders : (L : List Rolling.Step) → (r : Trail L) → Fintype (orders L r)
  | [],_ => inferInstanceAs (Fintype Unit)
  | S::L,r =>
    letI := enumerateOrders L r.2
    inferInstanceAs (Fintype (Equiv.Perm (Fin ((S.menu r.1.1.val).get r.1.2.1).fresh) × orders L r.2))
attribute [local instance] enumerateOrders

theorem ordersCard (L : List Rolling.Step) (r : Trail L) :
    Fintype.card (orders L r) = orderCount L r := by
  induction L with
  | nil => change Fintype.card Unit=1; simp
  | cons S L ih =>
    change Fintype.card (Equiv.Perm (Fin ((S.menu r.1.1.val).get r.1.2.1).fresh) × orders L r.2) = _
    rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,ih]
    rfl

variable (L : List Rolling.Step) (H c a d : ℕ) {e : Weights}

theorem coverOrders [DecidableEq (Wire L H c a d e)] (hits : Wire L H c a d e → ℕ) (r : Trail L)
    (reorder : orders L r → Wire L H c a d e)
    (same : ∀ o,orderCount L (reorder o).2 = orderCount L r)
    (copies : ∀ w,(univ.filter (fun o => reorder o=w)).card ≤ hits w) :
    1 ≤ ∑ w : Wire L H c a d e,(hits w:ℚ)/orderCount L w.2 := by
  haveI : Nonempty (orders L r) := Fintype.card_pos_iff.mp ((ordersCard L r).symm ▸ orderPos L r)
  apply byFibers (fun w : Wire L H c a d e => orderCount L w.2) hits reorder
  · intro o
    rw [ordersCard,same]
  · exact fun w => orderPos L _
  exact copies
#print axioms coverOrders
end

open Finset Contacts Batch Rolling Reentry.Partial.Flex.Wide
open scoped Classical
attribute [local instance] trails enumerateOrders
variable (L : List Rolling.Step) (H c a d : ℕ) {e : Weights}
    [DecidableEq (Wire L H c a d e)]

theorem blendCover {I : Type} (S : Finset I) (weight : I → ℚ)
    (positive : ∀ i∈S,0 ≤ weight i) (mass : 1 ≤ ∑ i∈S,weight i)
    (hits : I → Wire L H c a d e → ℕ) (r : I → Trail L)
    (reorder : ∀ i, orders L (r i) → Wire L H c a d e)
    (same : ∀ i∈S,∀ o,orderCount L (reorder i o).2=orderCount L (r i))
    (copies : ∀ i∈S,∀ w,(univ.filter (fun o => reorder i o=w)).card ≤ hits i w)
    (pay : Wire L H c a d e → ℚ)
    (cost : ∀ w,∑ i∈S,weight i*hits i w ≤ pay w) :
    1 ≤ ∑ w,pay w / orderCount L w.2 := by
  calc
    1 ≤ ∑ i∈S,weight i := mass
    _ ≤ ∑ i∈S,∑ w : Wire L H c a d e,weight i*hits i w / orderCount L w.2 := by
      apply sum_le_sum
      intro i hi
      simp_rw [mul_div_assoc,←mul_sum]
      exact le_mul_of_one_le_right (positive i hi)
        (coverOrders L H c a d (hits i) (r i) (reorder i) (same i hi) (copies i hi))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro w _
      rw [←sum_div]
      exact div_le_div_of_nonneg_right (cost w) (by positivity)

theorem quotaCover {I : Type} (S : Finset I) (width : I → ℚ) (target : ℚ)
    (positive : ∀ i∈S,0 ≤ width i) (need : 0 < target) (mass : target ≤ ∑ i∈S,width i)
    (hits : I → Wire L H c a d e → ℕ) (r : I → Trail L)
    (reorder : ∀ i, orders L (r i) → Wire L H c a d e)
    (same : ∀ i∈S,∀ o,orderCount L (reorder i o).2=orderCount L (r i))
    (copies : ∀ i∈S,∀ w,(univ.filter (fun o => reorder i o=w)).card ≤ hits i w)
    (pay : Wire L H c a d e → ℚ)
    (cost : ∀ w,∑ i∈S,min 1 (width i / target)*hits i w ≤ pay w) :
    1 ≤ ∑ w,pay w / orderCount L w.2 :=
  blendCover L H c a d S (fun i => min 1 (width i/target))
    (fun i m => le_min zero_le_one (div_nonneg (positive i m) need.le))
    (Reentry.Partial.Flex.Wide.Selection.fractional S width target need positive mass)
    hits r reorder same copies pay cost
#print axioms quotaCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
