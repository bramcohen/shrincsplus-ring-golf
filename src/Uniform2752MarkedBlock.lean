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

theorem block_zero (k : Fin 3) (r : Ticket) :
    block_arrivals k r 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  have h : 4+k.val+(4*(0 : Fin 11).val+i.val) ≤ 10 := by
    simp only [Fin.val_zero]
    omega
  rw [arrival_empty k r _ h] at hi
  exact notMem_empty _ hi

theorem block_rate (k : Fin 3) (r : Ticket) (b : Fin 11) :
    (block_arrivals k r b).card * 1024 ≤ Fintype.card Ticket := by
  let A := fun i : Fin 4 => arrival k r (4*b.val+i.val)
  have h : (block_arrivals k r b).card * 4096 ≤ 4 * Fintype.card Ticket := by
    calc
      _ ≤ (∑ i, (A i).card) * 4096 := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ i, (A i).card * 4096 := Finset.sum_mul ..
      _ ≤ ∑ _i : Fin 4, Fintype.card Ticket :=
        Finset.sum_le_sum (fun i _ => arrival_rate k r (4*b.val+i.val) (by omega))
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [Nat.mul_left_comm,show 4*1024 = (4096:ℕ) by decide]
  exact h

#print axioms block_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
