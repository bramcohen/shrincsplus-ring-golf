import Uniform2754OutsideTripleSharpCombine
import Uniform2754OutsideTripleFixed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
namespace Age
variable {q : ℕ} {H X : Type} [Fintype H] [DecidableEq H]

def piece (k : Fin 3) (j : ℕ) (hist : Names q → Routes q → H) (h : H) :=
  ∑ v : Names q, avg fun y => if hist v y = h then markedRate k j v y else 0

/-- The label injection is summed inside each history. Its multiplicity is
already part of the price when the schedule pays for the mandatory arrivals. -/
theorem routePartition (k : Fin 3) (j : ℕ) (hj : j ≤ 27)
    (hist : Names q → Routes q → H) (g : Fin 3 ↪ Fin q) :
    (q.descFactorial 3:ℚ) * (∑ s : Fin 3,pinCost j k (s,g)) =
      Load.unitCap k * ∑ h,piece k j hist h := by
  have e : (∑ v : Names q,pinCost j k v) =
      (q.descFactorial 3:ℚ) * (∑ s : Fin 3,pinCost j k (s,g)) := by
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro s _
    trans ∑ _ : Fin 3 ↪ Fin q,pinCost j k (s,g)
    · exact sum_congr rfl (fun f _ => sameCost j k s f g)
    rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
  rw [←e]
  unfold piece
  rw [sum_comm (s:= (univ : Finset H)) (t:= (univ : Finset (Names q))),mul_sum]
  apply sum_congr rfl
  intro v _
  rw [pinMarked k j v hj]
  unfold avg
  rw [←sum_div,sum_comm]
  simp

structure Package (q : ℕ) (X : Type) where
  plan : Plan q X
  initial : Fin 11 → X
  other : ℚ
  nn : 0 ≤ other
  rounded : Fin 11 → ℚ
  pos : ∀ b,0 ≤ rounded b
  up : ∀ b,plan.units b ≤ rounded b ^ 16

def Package.before (B : Package q X) :=
  B.other * ∏ b,tree (B.plan.jobs b) (B.plan.free b) (B.initial b)
def Package.after (B : Package q X) :=
  B.other * ∏ b,B.plan.factor b * B.rounded b

theorem orderedCell (k : Fin 3) (j : Fin 44) (hj : inRange j)
    (i : Fin 28) (hi : 3 ≤ i.val+1)
    (hist : Names (i.val+1) → Routes (i.val+1) → H)
    (bill : H → Package (i.val+1) X)
    (cover : ∀ h,piece k j.val hist h ≤ (bill h).before) :
    ordered j k i ≤ Load.unitCap k * ∑ h,(bill h).after := by
  rw [ordered,dif_pos hi,if_pos hj,routePartition k j.val hj.2 hist]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply sum_le_sum
  intro h _
  exact (cover h).trans (mul_le_mul_of_nonneg_left
    ((bill h).plan.pay (by omega) _ _ (bill h).pos (bill h).up) (bill h).nn)

#print axioms routePartition
#print axioms orderedCell
end Age
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
