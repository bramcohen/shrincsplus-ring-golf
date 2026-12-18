import Alias29ContactsOrdinary
import Alias29PointLink
import Alias29ExternalLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

theorem commonScale (k : Fin 3) : Load.unitCap k / ((Event.width k:ℚ)*2^44) ≤ unitScale := by
  fin_cases k <;> decide +kernel

variable (k : Fin 3) {n : ℕ} (a : Bucket n)
def missing (r : Ticket) := Event.regular k a r ∧ ¬ordinaryEvent k a r
def additional := Load.unitCap k * avg (fun r => Masks.ind (missing k a r))
theorem additionalPos : 0 ≤ additional k a := by
  refine mul_nonneg (Load.capPos _) (div_nonneg (sum_nonneg (fun _ _ => ?_)) (by positivity))
  unfold Masks.ind
  split <;> norm_num
theorem ordinaryRegular (r : Ticket) (h : ordinaryEvent k a r) : Event.regular k a r := by
  refine ⟨fun i hi => ?_,h.2⟩
  rcases h.1 i hi with d|d
  · exact Or.inl (visitedJoined _ _ _ _ d)
  · exact Or.inr d

theorem allRegular : External.regular k n a =
    additional k a + Load.unitCap k * ordinaryMass k a := by
  unfold External.regular External.amount additional ordinaryMass
  rw [←mul_add]
  unfold ShrincsGolfCandidate.CodeW.umean avg
  rw [←add_div,←sum_add_distrib]
  apply congrArg (fun z => Load.unitCap k * (z / Fintype.card Ticket))
  apply sum_congr rfl
  intro r _
  by_cases h : ordinaryEvent k a r
  · simp [missing,Masks.ind,h,ordinaryRegular k a r h]
  · simp [missing,Masks.ind,h]
theorem allPos : 0 ≤ External.regular k n a := by
  unfold External.regular External.amount
  exact mul_nonneg (Load.capPos _) (div_nonneg
    (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (by positivity))
theorem noneRegular (a : Bucket 0) : External.regular k 0 a = 0 := by
  have no (r : Ticket) : ¬Event.regular k a r := fun h => Fin.elim0 h.2.1.choose
  simp [External.regular,External.amount,ShrincsGolfCandidate.CodeW.umean,no]

abbrev Build (k : Fin 3) (n : ℕ) :=
  (Fin n → Core k) × Strip (Fin n) × (Fin n → Event.Other k)
def present (b : Build k n) (c : Fin n → Column) : Bucket n :=
  (drawAll k (Fin n)).symm (b.1,b.2.1,b.2.2,c)
def physical (hn : 0 < n) (b : Build k n) : Block where
  H := Fin n
  I := Fin n → Column
  hq := by simpa using hn
  μ := guardLaw (Fin n)
  t := paths (routeOf k ∘ b.1)
  pre := front k (tariff k (Load.unitCap k)) (tariffPos k (Load.capPos k)) b.1 b.2.1
  extra c := additional k (present k b c)
  extraPos c := additionalPos k (present k b c)
#print axioms commonScale
#print axioms physical
end
end Short2755.Primary.RootGame.Alias29.Reentry
