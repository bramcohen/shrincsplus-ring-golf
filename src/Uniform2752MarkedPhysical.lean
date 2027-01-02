import Uniform2752MarkedArrival

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local irreducible] Finset.univ

set_option maxRecDepth 12000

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

def physical (k : Fin 3) (q : ℕ) : Tests q where
  first r _ := visit k 0 ((Event.path k r).site 0)
  second r _ := visit k 4 ((Event.path k r).site 4)
  center r b _ := boundary k r b
  edge r b _ := block_arrivals k r b
  resolve r b _ := resolution k r b

private theorem fraction {S : Finset Ticket} {d : ℕ} (hd : 0 < d)
    (h : S.card * d ≤ Fintype.card Ticket) :
    (S.card : ℚ) ≤ Fintype.card Ticket * (1 / (d : ℚ)) := by
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : (0:ℚ) < d)]
  exact_mod_cast h

theorem physical_counts (k : Fin 3) (q : ℕ) : Counts k (physical k q) := by
  have hw : (Event.width k : ℚ) = width k := by simp [Event.width,width]
  constructor
  · intro r l
    rw [← hw]
    exact fraction (Event.limits k).1 (visit_rate k 0 (by decide)
      ((Event.path k r).site 0) (by fin_cases k <;> decide))
  · intro r l
    rw [← hw, ← Nat.cast_ofNat (n := 16), ← Nat.cast_mul]
    exact fraction (Nat.mul_pos (by decide) (Event.limits k).1)
      (visit_rate k 4 (by decide) ((Event.path k r).site 4) (by fin_cases k <;> decide))
  · intro r b l
    simpa only [physical,Nat.cast_ofNat] using fraction (by decide : 0 < 2048) (boundary_rate k r b)
  · intro r b l
    simpa only [physical,Nat.cast_ofNat] using fraction (by decide : 0 < 1024) (block_rate k r b)
  · intro r b l
    simpa only [physical,Nat.cast_ofNat] using fraction (by decide : 0 < 512) (resolution_rate k r b)
  · intro r b l
    rw [div_mul_div_comm,one_mul]
    simpa only [physical,Nat.cast_mul,Nat.cast_ofNat] using
      fraction (by decide : 0 < 2048*512) (overlap_rate k r b)
  · intro a r ha b
    obtain ⟨j,hj,e⟩ := ha.2
    exact necessary_resolution e (mem_Ico.mp hj).1 b

end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
