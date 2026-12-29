import Uniform2752MarkedArrival
set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local irreducible] Finset.univ

def block_arrivals (k : Fin 3) (r : Ticket) (b : Fin 11) : Finset Ticket :=
  univ.biUnion fun i : Fin 4 => arrival k r (4*b.val+i.val)

private theorem four_empty {X : Type} [DecidableEq X] (A : Fin 4 → Finset X)
    (empty : ∀ i, A i = ∅) : (univ.biUnion A) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  rw [empty] at hi
  exact notMem_empty _ hi

private theorem four_bound {X : Type} [DecidableEq X] (D : ℕ) (A : Fin 4 → Finset X)
    (rate : ∀ i, (A i).card * 4096 ≤ D) :
    (univ.biUnion A).card * 1024 ≤ D := by
  have h : (univ.biUnion A).card * 4096 ≤ 4 * D := by
    calc
      _ ≤ (∑ i, (A i).card) * 4096 := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ i, (A i).card * 4096 := Finset.sum_mul ..
      _ ≤ ∑ _i : Fin 4, D := Finset.sum_le_sum (fun i _ => rate i)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [Nat.mul_left_comm,show 4*1024 = (4096:ℕ) by decide]
  exact h

private theorem short_index (k : Fin 3) (i : Fin 4) :
    4+k.val+(4*(0 : Fin 11).val+i.val) ≤ 10 := by simp only [Fin.val_zero]; omega

private theorem turn_index (b : Fin 11) (i : Fin 4) : 4*b.val+i.val < 44 := by omega

theorem block_zero (k : Fin 3) (r : Ticket) :
    block_arrivals k r 0 = ∅ :=
  four_empty (fun i : Fin 4 => arrival k r (4*(0 : Fin 11).val+i.val))
    (fun i => arrival_empty k r _ (short_index k i))

theorem block_rate (k : Fin 3) (r : Ticket) (b : Fin 11) :
    (block_arrivals k r b).card * 1024 ≤ Fintype.card Ticket :=
  four_bound (Fintype.card Ticket) (fun i : Fin 4 => arrival k r (4*b.val+i.val))
    (fun i => arrival_rate k r _ (turn_index b i))

#print axioms block_zero
#print axioms block_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
