import Uniform2754HighSourceOrbitProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable (k : Fin 3) (i : ℕ) (y : Ticket)

def silent (i : ℕ) : Key i := fun _ => (false,false,false)

def dormant (a : Ticket) :=
  Event.owner k a ≠ Event.owner k y ∧
  (Event.path k a).site 8 ≠ (Event.path k y).site 8 ∧
  ∀ t,t ≤ i → (Event.path k a).site (t+1) ≠ Sibling (Event.path k y) t ∧
    Sibling (Event.path k a) t ≠ Sibling (Event.path k y) t ∧
    ∀ c,¬ Pair ((Event.path k a).site (t+1)) (step (Sibling (Event.path k y) t) c)

theorem quietTicket {a : Ticket} (h : dormant k i y a) :
    signature k i y a=silent i := by
  funext t
  obtain ⟨x,z,l⟩ := h.2.2 t (by omega)
  simp [signature,silent,childHit,send,x,z,l]

def silentFee (I : Test) (a : Ticket) := if I a then (1/2048:ℚ)/probability I else 0

theorem silentCost (I G : Test) (only : ∀ a,I a → signature k i y a=silent i)
    (fee : probability G≤1/2048) (key : Key i) :
    (∑ a : Ticket,if signature k i y a=key then Masks.ind (I a ∧ G a) else 0) ≤
    ∑ a : Ticket,if signature k i y a=key then silentFee I a else 0 := by
  by_cases live : ∃ a,I a
  · obtain ⟨a,t⟩ := live
    have pos : 0 < probability I := by
      unfold probability avg
      apply div_pos _ (by positivity)
      apply sum_pos' _ ⟨a,mem_univ _,by simp [Masks.ind,t]⟩
      intro j _
      unfold Masks.ind
      split <;> norm_num
    by_cases eq : key=silent i
    · subst key
      have z (a : Ticket) : (if signature k i y a=silent i then silentFee I a else 0) =
          Masks.ind (I a) * ((1/2048:ℚ)/probability I) := by
        by_cases h : I a <;> simp [silentFee,Masks.ind,h,show I a → signature k i y a=silent i from only a]
      simp_rw [z]
      rw [←sum_mul]
      have div : (0:ℚ)<Fintype.card Ticket := by positivity
      apply (div_le_div_iff_of_pos_right div).mp
      rw [mul_div_right_comm]
      change _ ≤ probability I * _
      rw [mul_div_cancel₀ _ pos.ne']
      apply le_trans _ fee
      unfold probability avg
      apply div_le_div_of_nonneg_right _ div.le
      apply sum_le_sum
      intro b _
      by_cases h : G b <;> simp [Masks.ind,h] <;> split_ifs <;> norm_num
    apply sum_le_sum
    intro b _
    by_cases h : I b
    · simp [only b h,Ne.symm eq]
    simp [Masks.ind,silentFee,h]
  simp [not_exists.mp live,Masks.ind,silentFee]

theorem silentSite (t : ℕ) (lo : 8 ≤ t) (hi : t≤44) (u : Site) (key : Key i) :
    (∑ a : Ticket,if signature k i y a=key then
      Masks.ind (dormant k i y a ∧ (Event.path k a).site t=u) else 0) ≤
    ∑ a : Ticket,if signature k i y a=key then silentFee (dormant k i y) a else 0 := by
  apply silentCost k i y _ (fun a => (Event.path k a).site t=u) (fun _ => quietTicket k i y)
  apply earlyPoint k t _ hi u
  exact lt_of_lt_of_le (by fin_cases k <;> decide : 1024 < Event.width k*2^8)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lo))
#print axioms silentSite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
