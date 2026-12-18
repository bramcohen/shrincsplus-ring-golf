import Uniform2754ChainCompactWindowPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option maxRecDepth 22000

abbrev Table := ℕ → ℕ → ℕ → ℚ
abbrev Profile := ℕ → ℕ → ℚ

/-- Sparse positive certificates indexed by the remaining number of labels,
    the depth cutoff, and the outstanding covered length. -/
inductive Plan (p : Profile) (f : Table) : ℕ → ℕ → ℕ → Prop where
  | waive {v d m} (h : 1 ≤ f v d m) : Plan p f v d m
  | empty {v d m} (h : v*2^(10-d) < m) : Plan p f v d m
  | split {v d m} (small : d < 9) (more : Plan p f v (d+1) m)
      (less : Plan p f (v-1) d (m-2^(10-d)))
      (pay : f v (d+1) m+p v d*f (v-1) d (m-2^(10-d)) ≤ f v d m) :
      Plan p f v d m
  | shift {v d m s} (lo : 2 ≤ s) (hi : v*s < m)
      (less : ∀ c ∈ Ico d 9, Plan p f (v-1) d (m-2^(10-c)))
      (pay : (∑ c ∈ Ico d 9, ((min m (2^(10-c))-s:ℕ):ℚ) *
        (p v c*f (v-1) d (m-2^(10-c)))) ≤ ((m-v*s:ℕ):ℚ)*f v d m) :
      Plan p f v d m

variable {k : Fin 3} {t n d m v : ℕ} {r : Ticket} {S : Finset (Fin n)}
    {W : Bucket n → ℚ} {ρ : Fin n → ℕ → ℚ} {p : Profile} {f : Table}

theorem capAmount (k : Fin 3) (t : ℕ) (r x : Ticket) (d : ℕ) :
    amount k t r x d ≤ 2^(10-d) := by
  unfold amount
  split
  · rename_i h
    obtain ⟨c,cd,hc,b,hb,hit⟩ := h
    exact (width hc hb hit).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.zero_le _

theorem Plan.sound (ok : Plan p f v d m) (nn : ∀ a,0 ≤ W a)
    (rates : Rates k t r W ρ) (nonneg : ∀ i c, 0 ≤ ρ i c)
    (agg : ∀ A : Finset (Fin n), ∀ c < 9, ∑ i ∈ A,ρ i c ≤ p A.card c)
    (pos : ∀ u j b, 0 ≤ f u j b) (h : S.card=v) :
    bill k t r W S d m ≤ f v d m * ∑ a,W a := by
  let Z := ∑ a,W a
  have z : 0 ≤ Z := sum_nonneg fun a _ => nn a
  induction ok generalizing S with
  | @waive v d m pay =>
    refine le_trans (b:=1*Z) ?_ (mul_le_mul_of_nonneg_right pay z)
    rw [one_mul]
    exact sum_le_sum fun a _ => by split <;> first | exact nn a | exact le_rfl
  | @empty v d m short =>
    have bad (a : Bucket n) : ¬ passes k t r S d m a := by
      intro yes
      have cap := sum_le_sum (s:=S) fun i _ => capAmount k t r (a i) d
      rw [sum_const,smul_eq_mul,h] at cap
      exact short.not_ge (le_trans yes cap)
    unfold bill
    rw [sum_eq_zero fun a _ => if_neg (bad a)]
    exact mul_nonneg (pos _ _ _) z
  | @split v d m small more less pay ih1 ih2 =>
    refine (splitBill nn).trans (le_trans ?_ (mul_le_mul_of_nonneg_right pay z))
    rw [add_mul,mul_assoc]
    apply add_le_add (ih1 h)
    refine boundOffer rates nonneg small (fun i hi => ih2 ?_) ?_ (mul_nonneg (pos _ _ _) z)
    · rw [card_erase_of_mem hi,h]
    · rw [←h];exact agg S d small
  | @shift v d m s lo hi less pay ih =>
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi) : (0:ℚ)<(↑(m-v*s:ℕ)))
    have main := shiftedBill (k:=k) (t:=t) (r:=r) (m:=m) (S:=S) (d:=d) nn lo
    rw [h,sum_comm] at main
    rw [←mul_assoc]
    refine main.trans (le_trans ?_ (mul_le_mul_of_nonneg_right pay z))
    rw [sum_mul]
    apply sum_le_sum
    intro c hc
    rw [←mul_sum,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine boundOffer rates nonneg (mem_Ico.mp hc).2 (fun i hi => ih c hc ?_) ?_
      (mul_nonneg (pos _ _ _) z)
    · rw [card_erase_of_mem hi,h]
    · rw [←h];exact agg S c (mem_Ico.mp hc).2

#print axioms Plan.sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length
