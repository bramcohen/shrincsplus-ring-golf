import Uniform2754OutsideTripleFutureBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000

theorem coverCost {X I : Type} [Fintype X] [Fintype I] (P : X → Prop) (B : I → X → Prop)
    (W : X → ℚ) (nn : ∀ x,0 ≤ W x) (cover : ∀ x,P x → ∃ i,B i x) :
    (∑ x,if P x then W x else 0) ≤ ∑ i,∑ x,if B i x then W x else 0 := by
  rw [sum_comm (s:=(univ : Finset I))]
  apply sum_le_sum
  intro x _
  have b (i : I) (_ : i ∈ univ) : 0 ≤ if B i x then W x else 0 := ite_nonneg (nn _) le_rfl
  split
  · rename_i h
    obtain ⟨i,hi⟩ := cover x h
    exact (if_pos hi).symm.le.trans (single_le_sum b (mem_univ i))
  exact sum_nonneg b

variable {k : Fin 3} {s a c t : ℕ} {r : Ticket} {l : ℤ}
set_option linter.constructorNameAsVariable false in
theorem blockPrice (mid : t+1+c = s+11+a) (hs : s+22 ≤ 44) (ha : a ≤ 11)
    (W : Ticket → ℚ) (nn : ∀ x,0 ≤ W x)
    (ok : ∀ x z, same k s x z → W x ≤ W z) :
    (∑ x, if block k t r c a l x then W x else 0) ≤
    (2^a/2047:ℚ) * ∑ x,W x := by
  let B := fun (w : Bits a) x => block k t r c a l x ∧ read (Event.path k x) (s+11) a = w
  have cov : ∀ x, block k t r c a l x → ∃ w, B w x := fun x h => ⟨_,h,rfl⟩
  have uniq : ∀ w x y z, B w x → B w y → same k s x z → same k s y z → x=y := by
    intro w x y z px py u v
    exact blockUnique mid hs ha u v px.1 py.1 (px.2.trans py.2.symm)
  clear_value B
  refine (coverCost (block k t r c a l) B W nn cov).trans ?_
  have bound (w : Bits a) : (∑ x,if B w x then W x else 0) ≤ (1/2047:ℚ) * ∑ x,W x := by
    refine disjointCharge (B w) (same k s) W (1/2047) nn (by norm_num) (uniq w) ?_
    intro x _
    rw [←sum_filter]
    have h := sum_le_sum (s:=univ.filter (same k s x)) (fun z hz => ok x z (mem_filter.mp hz).2)
    rw [sum_const,nsmul_eq_mul] at h
    have d : (2047:ℚ) ≤ (univ.filter (same k s x)).card := by exact_mod_cast count k hs x
    have b := (mul_le_mul_of_nonneg_right d (nn x)).trans h
    linarith only [b]
  refine (sum_le_sum (s:=univ) (fun w _ => bound w)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,bitCount,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

#print axioms blockPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
