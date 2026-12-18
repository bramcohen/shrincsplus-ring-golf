import Uniform2754OutsideTriplePrefixSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
open Finset Contacts Batch Function Tensor Paths Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000
variable {n : ℕ} {k : Fin 3} {j : ℕ} {r : Ticket}

def price (j n : ℕ) : ℚ := 4 * (n * cost 22 + 3 * cost (min 22 (j+1)))

theorem mean (hj : 14 ≤ j) (top : j ≤ 27) (r : Ticket) (v : Names n) :
    (avg fun a => Masks.ind (pins j k a r v)) ≤ price j n * avg (booked k j r v) := by
  let W := booked k j r v
  have nn : ∀ a,0 ≤ W a := fun _ => indNN _
  let B (z : Fin n × Bool × Bool) (a : Bucket n) :=
    slotSite k r z.2.1 z.2.2 ((Event.path k (a z.1)).site 11)
  have h := unionCost (fun a => pins j k a r v) (fun _ => False) B W nn (by
    intro a p
    have paid : W a = 1 := by
      have u := ((admission k j r a v).mp p).2
      have g := (serves_iff k r a).mpr p.1.1.1.2
      unfold W booked Masks.ind
      rw [if_pos (And.intro u g)]
    obtain ⟨i,c,b,u⟩ := slotCover (by omega : 10 < j) p.1.1
    exact ⟨paid,Or.inr ⟨(i,c,b),u⟩⟩)
  simp only [if_false,sum_const_zero,zero_add] at h
  let m := min 22 (j+1)
  let rate (i : Fin n) := cost 22 + if i ∈ named v then cost m else 0
  have term (z : Fin n × Bool × Bool) :
      (∑ a, if B z a then W a else 0) ≤ rate z.1 * ∑ a,W a := by
    by_cases yes : z.1 ∈ named v
    · refine le_trans (single (k:=k) (r:=r) z.1 z.2.1 z.2.2 (by dsimp [m];omega : 15 ≤ m)
        (min_le_left _ _) nn (fun a => invariant top (min_le_left _ _) v a z.1 (fun _ => min_le_right _ _))) ?_
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun a _ => nn a))
      simp only [rate,if_pos yes]
      exact le_add_of_nonneg_left (by unfold cost; positivity)
    simp only [rate,if_neg yes,add_zero]
    exact single (k:=k) (r:=r) z.1 z.2.1 z.2.2 (by decide) le_rfl nn
      (fun a => invariant top le_rfl v a z.1 (fun u => (yes u).elim))
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine h.trans ((sum_le_sum fun z _ => term z).trans_eq ?_)
  rw [←sum_mul]
  have card : (named v).card = 3 := by
    rw [named,card_image_of_injective _ v.2.injective,card_univ,Fintype.card_fin]
  have eq : (∑ z : Fin n × Bool × Bool, rate z.1) = price j n := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    rw [←mul_sum]
    unfold rate
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_filter,
        filter_mem_eq_inter,univ_inter,sum_const,card,nsmul_eq_mul]
    norm_num [price,m]
  rw [eq]

#print axioms mean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
