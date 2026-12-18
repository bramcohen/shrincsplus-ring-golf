import Uniform2754OutsideTripleReturn
import Uniform2754OutsideTriplePhysicalBoxes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 5500

structure Packet where
  accepts : Draw → Prop
  cost : ℚ
  bounded : (∑ x : Draw, Masks.ind (accepts x)) ≤ cost

theorem ind_nonneg (p : Prop) : 0 ≤ Masks.ind p := by
  unfold Masks.ind; split <;> norm_num

def Packet.exact (P : Draw → Prop) : Packet :=
  ⟨P,∑ x, Masks.ind (P x),le_rfl⟩

def Packet.empty : Packet := ⟨fun _ => False,0,by simp [Masks.ind]⟩

def Packet.merge {I : Type} [Fintype I] (L : I → Packet) : Packet where
  accepts x := ∃ i, (L i).accepts x
  cost := ∑ i, (L i).cost
  bounded := by
    apply le_trans _ (sum_le_sum (fun i _ => (L i).bounded))
    rw [sum_comm (s:=univ (α:=I))]
    apply sum_le_sum
    intro x _
    by_cases h : ∃ i, (L i).accepts x
    · obtain ⟨i,hi⟩ := h
      apply le_trans _ (single_le_sum (f:=fun j => Masks.ind ((L j).accepts x))
        (fun _ _ => ind_nonneg _) (mem_univ i))
      rw [Masks.ind,if_pos (show ∃ i, (L i).accepts x from ⟨i,hi⟩),Masks.ind,if_pos hi]
    rw [Masks.ind,if_neg h]
    exact sum_nonneg (fun _ _ => ind_nonneg _)

theorem merge_cost {I : Type} [Fintype I] (L : I → Packet) :
    (Packet.merge L).cost = ∑ i, (L i).cost := rfl

def Packet.raise (P : Packet) (b : ℚ) (h : P.cost ≤ b) : Packet :=
  ⟨P.accepts,b,P.bounded.trans h⟩

private theorem rectCount {X : Type} [Fintype X] (S : Fin 3 → Finset X) :
    (∑ x : Fin 3 → X, Masks.ind (∀ i, x i ∈ S i)) = box S := by
  simp_rw [Masks.allProduct]
  rw [←Fintype.prod_sum (fun i t => Masks.ind (t ∈ S i))]
  apply prod_congr rfl
  intro i _
  rw [← sum_subset (subset_univ (S i)) (f:=fun t => Masks.ind (t ∈ S i))
    (fun t _ ht => by simp [Masks.ind,ht])]
  have eq : (∑ t ∈ S i, Masks.ind (t ∈ S i)) = ∑ _ ∈ S i, (1:ℚ) :=
    sum_congr rfl (fun t ht => by simp [Masks.ind,ht])
  rw [eq,sum_const,nsmul_eq_mul,mul_one]

def rect (S : Fin 3 → Finset Ticket) : Packet where
  accepts x := ∀ i, x i ∈ S i
  cost := box S
  bounded := (rectCount S).le

variable {k : Fin 3} {j : ℕ} {r : Ticket} {s : Fin 3}
    {A : Carrier (Event.path k) k r j s}

def zeroPacket (A : Carrier (Event.path k) k r j s) :=
  (rect A.S).raise (capacity A) (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => sparseCount (A.old i)))

def one (a : Physical.Route A) :=
  (Packet.merge fun i : Fin 3 => rect fun h => if h=i then a.W h else A.S h).raise
    (capacity A*a.fee*((top (far s) (near s) [a.goal.age]:ℚ)/2048^1)) (Physical.boxes1 a)

def two (a b : Physical.Route A) :=
  (Packet.merge fun i : Fin 3 => Packet.merge fun l : Fin 3 =>
    if i ≠ l then rect fun h => if h=i then a.W h else if h=l then b.W h else A.S h
    else Packet.empty).raise
    (capacity A*a.fee*b.fee*((top (far s) (near s) [a.goal.age,b.goal.age]:ℚ)/2048^2)) (by
      simp only [merge_cost,apply_ite Packet.cost]
      exact Physical.boxes2 a b)

def three (a b c : Physical.Route A) :=
  (Packet.merge fun i : Fin 3 => Packet.merge fun l : Fin 3 => Packet.merge fun m : Fin 3 =>
    if i ≠ l ∧ l ≠ m ∧ i ≠ m then rect fun h =>
      if h=i then a.W h else if h=l then b.W h else if h=m then c.W h else A.S h
    else Packet.empty).raise
    (capacity A*a.fee*b.fee*c.fee*
      ((top (far s) (near s) [a.goal.age,b.goal.age,c.goal.age]:ℚ)/2048^3)) (by
      simp only [merge_cost,apply_ite Packet.cost]
      exact Physical.boxes3 a b c)

variable {n : ℕ}

theorem covered {P : Draw → Prop} (C : Packet) (h : ∀ x, P x → C.accepts x) :
    (∑ x, Masks.ind (P x)) ≤ C.cost := by
  apply le_trans _ C.bounded
  refine sum_le_sum fun x _ => ?_
  by_cases e : P x
  · simp [Masks.ind,e,h x e]
  rw [Masks.ind,if_neg e]
  exact ind_nonneg _

def fallback (P : Draw → Prop) (C : Packet) :=
  C.cost + ∑ x, Masks.ind (P x ∧ ¬ C.accepts x)

theorem with_fallback (P : Draw → Prop) (C : Packet) :
    (∑ x, Masks.ind (P x)) ≤ fallback P C := by
  unfold fallback
  apply le_trans _ (add_le_add C.bounded le_rfl)
  rw [←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases a : P x <;> by_cases b : C.accepts x <;> simp [Masks.ind,a,b]

theorem pin_covered (j : ℕ) (k : Fin 3) (v : Names n) (C : Bucket n → Ticket → Packet)
    (h : ∀ a r x, hits j k v a r x → (C a r).accepts x) :
    pinCost j k v ≤ charge k (fun a r => (C a r).cost) :=
  price j k v _ (fun a r => covered _ (h a r))

theorem pin_fallback (j : ℕ) (k : Fin 3) (v : Names n) (C : Bucket n → Ticket → Packet) :
    pinCost j k v ≤ charge k (fun a r => fallback (hits j k v a r) (C a r)) :=
  price j k v _ (fun _ _ => with_fallback _ _)

#print axioms three
#print axioms pin_covered
#print axioms pin_fallback
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
