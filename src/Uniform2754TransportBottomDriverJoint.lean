import Uniform2754TransportBottomDriverRent
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Action
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K : Type} [Fintype K] [DecidableEq K] (w : Layout K) (E : K × Coord → Finset Label)
    (d : K × Coord) (act : Action (K × Coord))
def live (x : K × Coord → Label) : Prop :=
  (w.firstOperand E (act.view x).1 (act.view x).2).isSome
def rent := Probe.rent (live w E act)
theorem step (small : ∀ i, (E i).card ≤ 24) :
    (∑ x ∈ box E, Probe.weight E x * Probe.debit (query w E d act) x) ≤
    ∑ x ∈ box E, Probe.weight E x * rent w E act x := by
  apply Probe.rented E small _ _ (blind w E d act)
  intro x _ hit y _ same
  obtain ⟨i,h⟩ := (hit_iff w E d act x).mp hit
  have hr := w.private_operand E (act.view x).1 _ _ h
  have eq : query w E d act x = (i,x i) := by rw [query,h]; rfl
  rw [eq] at same
  rw [live,act.respects x i hr y same,h]
  rfl

variable {n : ℕ} (p : Fin n → Action (K × Coord))
def bill (x : K × Coord → Label) := ∑ i, rent w E (p i) x
def hits (x : K × Coord → Label) := ∑ i, Probe.debit (query w E d (p i)) x
def refund (x : K × Coord → Label) := n * f - bill w E p x

theorem combined (small : ∀ i, (E i).card ≤ 24) :
    (∑ x ∈ box E, Probe.weight E x * (hits w E d p x + refund w E p x)) ≤ n * f := by
  simp only [hits,refund,bill,mul_add,mul_sub,mul_sum,sum_add_distrib,sum_sub_distrib]
  rw [← sum_mul,Probe.total E small,one_mul,sum_comm,sum_comm (s:=box E)]
  have h := sum_le_sum (s:=Finset.univ) (fun i _ => step w E d (p i) small)
  exact (add_le_add_left h _).trans_eq (add_sub_cancel _ _)

theorem positive (x : K × Coord → Label) : 0 ≤ hits w E d p x :=
  sum_nonneg fun i _ => by unfold Probe.debit; split <;> decide

theorem single (x : K × Coord → Label) (i : Fin n) (h : Probe.hit (query w E d (p i)) x) :
    1 ≤ hits w E d p x := by
  have t : Probe.debit (query w E d (p i)) x = 1 := if_pos h
  rw [← t]
  exact single_le_sum (f:=fun j => Probe.debit (query w E d (p j)) x)
    (fun _ _ => by unfold Probe.debit; split <;> decide) (mem_univ i)

#print axioms combined
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Action

