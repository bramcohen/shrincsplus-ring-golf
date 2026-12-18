import Uniform2754OutsideTripleWindowDirect
import Uniform2754OutsideTripleTensorPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function Tensor Repair Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {k : Fin 3} {n j : ℕ}

theorem unionCost {X I : Type} [Fintype X] [Fintype I] (P A : X → Prop) (B : I → X → Prop)
    (W : X → ℚ) (nn : ∀ x,0 ≤ W x) (cover : ∀ x,P x → W x=1 ∧ (A x ∨ ∃ i,B i x)) :
    (∑ x,Masks.ind (P x)) ≤ (∑ x, if A x then W x else 0) +
      ∑ i,∑ x,if B i x then W x else 0 := by
  rw [sum_comm (s:=(univ : Finset I)) (t:=(univ : Finset X)),←sum_add_distrib]
  apply sum_le_sum
  intro x _
  have b (i : I) (_ : i ∈ univ) : 0 ≤ if B i x then W x else 0 := ite_nonneg (nn _) le_rfl
  unfold Masks.ind
  split
  · rename_i h
    obtain ⟨u,a|⟨i,bi⟩⟩ := cover x h
    · exact le_trans (le_of_eq (by rw [if_pos a,u])) (le_add_of_nonneg_right (sum_nonneg b))
    refine le_trans ?_ (le_add_of_nonneg_left (ite_nonneg (nn _) le_rfl))
    exact le_trans (le_of_eq (by rw [if_pos bi,u])) (single_le_sum b (mem_univ i))
  exact add_nonneg (ite_nonneg (nn _) le_rfl) (sum_nonneg b)

theorem pinMean (hj : j ≤ 10) (hn : n ≤ 28) (r : Ticket) (v : Names n) :
    (avg fun a => Masks.ind (pins j k a r v)) ≤
      (678/1000000 + 2*n/2047) * avg (booked k j r v) := by
  let W := booked k j r v
  let B := fun (z : Fin n × Bool) (a : Bucket n) => contactAt k r z.2 (a z.1)
  have h := unionCost (fun a => pins j k a r v) (fun a => repair 23 k n a r) B W
    (fun _ => indNN _) (by
      intro a hit
      obtain ⟨paid,rep|⟨i,b,yes⟩⟩ := pinCover hj r v a hit
      · exact ⟨paid,Or.inl rep⟩
      exact ⟨paid,Or.inr ⟨(i,b),yes⟩⟩)
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have c := sum_le_sum (s:=univ) (fun z : Fin n × Bool => fun _ =>
    bookedContact (k:=k) hj r v z.1 z.2)
  refine h.trans ((add_le_add (bookedRepair (k:=k) (j:=j) (t:=23) (by omega) (by decide) hn r v) c).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms pinMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
