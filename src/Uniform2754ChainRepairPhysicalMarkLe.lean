import Uniform2754ChainRepairPhysicalPrice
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {c : Account} {N : ℕ} {p : Lane} {u : Visit} {r : Run}

def factor (p : Lane) : ℚ := if p=.d then 1/3 else 1
def markRate (u : Visit) (p : Lane) := u.fee 1 (decide (p≠.none)) * factor p

theorem factorNN (p : Lane) : 0 ≤ factor p := by unfold factor;split <;> norm_num

theorem markRateNN (u : Visit) (p : Lane) : 0 ≤ markRate u p :=
  mul_nonneg (markerNN u _) (factorNN _)

theorem markAfter {M : ℚ} (m : 0 ≤ M) (eq : u.block=s) :
    reserve N (.marked u M) (s+4) p ≤ M * markRate u p := by
  by_cases z : p=.none
  · subst p
    simp [reserve,settle,fee,markRate,factor]
    exact le_of_eq (markerLinear ..)
  have nn : 0 ≤ u.fee M true := by
    rw [markerLinear]
    exact mul_nonneg m (markerNN ..)
  rw [reserve,if_neg z,markRate,decide_eq_true z,←mul_assoc,←markerLinear]
  have age (d : p=.d) : far (.marked u M) (earliest (s+4) p)=true := by
    apply decide_eq_true
    subst p
    simp only [distant,Visit.date,earliest,eq]
    omega
  by_cases d : p=.d
  · rw [age d,factor,if_pos d,price,if_pos rfl,fee,mul_one_div]
  rw [factor,if_neg d,mul_one,price,fee]
  split
  · linarith
  exact le_rfl

theorem markLe (h : sound c) (eq : u.block=s) (vs : List Visit) :
    reserve N ((choose s c .dark (u::vs)).target s c) (s+4) p ≤
      reserve N c s ((view .dark (u::vs)).advances (decide (s=32)) p) * markRate u p := by
  change reserve N (.marked u (price c (far c (u.date+1+u.grade)))) (s+4) p ≤ _
  refine (markAfter (priceNN h _) eq).trans (mul_le_mul_of_nonneg_right ?_ (markRateNN _ _))
  simp only [view,if_true]
  split <;> simp only [Operation.advances,reserve,reduceCtorEq,if_false] <;> apply priceLe h
  · simp [earliest,Visit.date,eq];omega
  rename_i no
  unfold Visit.now at no
  simp only [earliest,Visit.date,eq]
  split <;> omega

#print axioms markLe
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

