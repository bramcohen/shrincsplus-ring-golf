import Alias29ContactsGuardOnly
import Alias29ContactsScale
import Uniform2754OutsideTripleResidualSplit
import Uniform2754FinalBalance21
import Uniform2754OutsideTripleResidualGate
import Uniform2754FinalOccurrence21
import Uniform2754OutsideTripleReturnCoarse
import Uniform2754OutsideTripleCalendar
import Uniform2754OutsideTripleTotals
import Uniform2754OrdinaryHistoryCarrier
import Uniform2754OrdinaryHistoryProbe
import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
variable (k : Fin 3)
abbrev Terminal := Site × PhysicalRanks.Column
def tag (x : Ticket) : Terminal := ((Event.path k x).site 44,(draw k x).2.2.1)
theorem readTag (x : Ticket) :
  realize (tag k x).1 (tag k x).2 = Event.terminal k x := by
 have h := sameEnd k x
 rw [drawSite k x 44 le_rfl] at h
 exact h
def colRate (k : Fin 3) (c : PhysicalRanks.Column) :=
 avg (fun e : Returns.Extra k => Masks.ind (e.2.1 = c))
theorem colRate_nonneg (c : PhysicalRanks.Column) : 0 ≤ colRate k c := by
 unfold colRate avg
 apply div_nonneg _ (Nat.cast_nonneg _)
 apply sum_nonneg
 intro e _
 unfold Masks.ind
 split <;> norm_num
theorem siteMass (P : Core k → Prop) (z : Terminal) :
  (avg fun x : Ticket => if tag k x=z then Masks.ind (P (draw k x).1) else 0) =
  (avg fun x : Ticket => Masks.ind (P (draw k x).1 ∧ (Event.path k x).site 44 = z.1)) *
   colRate k z.2 := by
 have eq (x : Ticket) : (if tag k x=z then Masks.ind (P (draw k x).1) else 0) =
   Masks.ind (P (draw k x).1 ∧ (Event.path k x).site 44 = z.1) *
    Masks.ind ((draw k x).2.2.1 = z.2) := by
  by_cases hp : P (draw k x).1
  · by_cases hy : (Event.path k x).site 44 = z.1
    · by_cases hc : (draw k x).2.2.1 = z.2 <;>
       simp [Masks.ind,tag,Prod.ext_iff,hp,hy,hc]
    simp [Masks.ind,tag,Prod.ext_iff,hp,hy]
  simp [Masks.ind,hp]
 simp_rw [eq,←drawSite k _ 44 le_rfl]
 let f := fun (x : Ticket) => Masks.ind (P (draw k x).1 ∧
  (routeOf k (draw k x).1).site 44 = z.1)
 rw [avgCongr (draw k) (fun x => f x * Masks.ind ((draw k x).2.2.1 = z.2)),
  avgCongr (draw k) f]
 have h {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (u : A → ℚ) (g : B → ℚ) :
   avg (fun p : A × B => u p.1 * g p.2) = avg (fun p : A × B => u p.1) * avg g := by
  rw [avgProd,avgProd (fun p : A × B => u p.1)]
  simp only [avgConst,avgTimes]
  exact Paired.avgRight u (avg g)
 simp only [f,Equiv.apply_symm_apply]
 letI : Nonempty (Returns.Extra k) := ⟨(draw k (Classical.arbitrary Ticket)).2⟩
 exact h (fun c : Core k => Masks.ind (P c ∧ (routeOf k c).site 44 = z.1))
  (fun e : Returns.Extra k => Masks.ind (e.2.1 = z.2))
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
theorem dominated (P : I → A → Prop) (f : A → B) (F : (I → B) → ℚ)
  (pos : ∀ y, 0 ≤ F y) (d : I → ℚ)
  (dom : ∀ i b, (avg fun x => if f x=b then Masks.ind (P i x) else 0) ≤
    d i * (avg fun x => if f x=b then (1:ℚ) else 0)) :
  (avg fun a : I → A => Masks.ind (∀ i,P i (a i)) * F (f ∘ a)) ≤
   (∏ i,d i) * avg (fun a : I → A => F (f ∘ a)) := by
 simp_rw [Masks.allProduct (fun i => P i _)]
 have e := disintegrate (fun (_ : I) (_ : A) => (1:ℚ)) f F
 simp only [prod_const_one,one_mul] at e
 rw [disintegrate (fun i x => Masks.ind (P i x)) f F,e,mul_sum]
 apply sum_le_sum
 intro b _
 rw [←mul_assoc,←prod_mul_distrib]
 apply mul_le_mul_of_nonneg_right _ (pos b)
 apply prod_le_prod _ (fun i _ => dom i (b i))
 intro i _
 unfold avg
 exact div_nonneg (sum_nonneg fun _ _ => ite_nonneg (ite_nonneg zero_le_one le_rfl) le_rfl)
  (Nat.cast_nonneg _)
#print axioms siteMass
#print axioms dominated
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
