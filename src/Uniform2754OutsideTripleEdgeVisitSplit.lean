import Uniform2754OutsideTripleEdgeVisitPrice
import Uniform2754OutsideTripleTensorAssignment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Tensor
open _root_.Alias29.Digest (Ticket Ranks)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

private theorem leaveMiddle {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty B]
    (f : A → C → ℚ) (g : B → ℚ) :
    (avg fun p : A × B × C => f p.1 p.2.2 * g p.2.1) =
      (avg fun p : A × B × C => f p.1 p.2.2) * avg g := by
  rw [avgProd,avgProd (B:=B × C),←Paired.avgRight]
  apply congrArg avg
  funext a
  rw [avgProd,avgProd (B:=C)]
  simp only [Paired.avgRight,avgConst,avgTimes]

def order (k : Fin 3) (l : Trace) (g : Vector11 → Prop) (x : Ticket) :=
  seen k l x ∧ g (draw k x).2.1

theorem splitRank (k : Fin 3) {l : Trace} (e : valid l) (ht : time l ≤ 44)
    (g : Vector11 → Prop) (z : Tensor.Terminal) :
    localCost k (order k l g) z = localCost k (seen k l) z * probability g := by
  let D (c : Core k) := ∀ p ∈ l, (routeOf k c).site p.1=p.2
  let F (c : Core k) (v : PhysicalRanks.Column × Event.Other k) :=
    if ((routeOf k c).site 44,v.1)=z then Masks.ind (D c) else 0
  have q (x : Ticket) : F (draw k x).1 (draw k x).2.2 =
      if tag k x=z then Masks.ind (seen k l x) else 0 := by
    have eq : D (draw k x).1 = seen k l x := by
      apply propext
      exact forall_congr' fun p => forall_congr' fun h =>
        by rw [drawSite k x p.1 ((upper e p h).trans ht)]
    simp only [F,eq,drawSite k x 44 le_rfl,tag]
    split <;> rename_i h <;> simp only [h,if_true,if_false]
  have p (x : Ticket) :
      (if tag k x=z then Masks.ind (order k l g x) else 0) =
        F (draw k x).1 (draw k x).2.2 * Masks.ind (g (draw k x).2.1) := by
    rw [q]
    unfold order Masks.ind
    split_ifs <;> simp_all only [mul_zero,mul_one,zero_mul] <;> tauto
  unfold localCost probability
  simp_rw [p,←q]
  rw [avgCongr (draw k),avgCongr (draw k) (fun x => F (draw k x).1 (draw k x).2.2)]
  simp only [Equiv.apply_symm_apply]
  haveI : Nonempty Vector11 := ⟨(Paths.splitRanks 0).1⟩
  exact leaveMiddle F (fun r => Masks.ind (g r))

theorem pureRoute (k : Fin 3) {l : Trace} (e : valid l) :
    probability (seen k l) = routeFee k l := by
  haveI : Nonempty Ranks := ⟨0⟩
  simpa only [one_mul,avgConst,probability] using routeRank k e (fun _ => 1)

theorem pinned (k : Fin 3) {l : Trace} (e : valid l) (ht : time l ≤ 44)
    (z : Tensor.Terminal) :
    localCost k (seen k l) z = routeFee k ((44,z.1)::l) * colRate k z.2 := by
  let D (c : Core k) := ∀ p ∈ l, (routeOf k c).site p.1=p.2
  have eq (x : Ticket) : D (draw k x).1 = seen k l x := by
    apply propext
    exact forall_congr' fun p => forall_congr' fun h =>
      by rw [drawSite k x p.1 ((upper e p h).trans ht)]
  have a := siteMass k D z
  simp only [eq] at a
  refine a.trans ?_
  rw [←pureRoute k (show valid ((44,z.1)::l) from ⟨by decide,ht,e⟩)]
  simp only [probability,seen,List.forall_mem_cons,and_comm]

#print axioms splitRank
#print axioms pinned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
