import Uniform2754HighSourceOrbitInterval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable (k : Fin 3) (i : ℕ) (y : Ticket)

def quiet (a : Ticket) :=
  Event.owner k a ≠ Event.owner k y ∧
  (Event.path k a).site 8 ≠ (Event.path k y).site 8 ∧
  signature k i y a=silent i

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
      by_cases h : G b <;> simp [Masks.ind,h]; split_ifs <;> norm_num
    apply sum_le_sum
    intro b _
    by_cases h : I b
    · simp [only b h,Ne.symm eq]
    simp [Masks.ind,silentFee,h]
  simp [not_exists.mp live,Masks.ind,silentFee]

theorem silentSite (t : ℕ) (lo : 8 ≤ t) (hi : t≤44) (u : Site) (key : Key i) :
    (∑ a : Ticket,if signature k i y a=key then
      Masks.ind (quiet k i y a ∧ (Event.path k a).site t=u) else 0) ≤
    ∑ a : Ticket,if signature k i y a=key then silentFee (quiet k i y) a else 0 := by
  apply silentCost k i y _ (fun a => (Event.path k a).site t=u) (fun _ h => h.2.2)
  apply earlyPoint k t _ hi u
  exact lt_of_lt_of_le (by fin_cases k <;> decide : 1024 < Event.width k*2^8)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lo))
#print axioms silentSite
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

/-- Each suffix index has the same number of copies after lifting to natural labels. -/
theorem activeSite {X : Type} (S : Finset X) (a : ℤ) (L B D s m : ℕ)
    (pow : L*D*B=2^s) (pos : 0<B) (sep : 1 ≤ a ∨ a+L ≤ 0)
    (left : 1 - (L:ℤ)*B ≤ a) (right : a+L ≤ (L:ℤ)*B)
    {u : ℤ} (p : cone D u) (count : S.card=L*D*m)
    (idx tag : X → ℕ) (rangeIdx : ∀ x ∈ S,idx x<L*D)
    (rangeTag : ∀ x ∈ S,tag x < m)
    (inj : Set.InjOn (fun x => (idx x,tag x)) S) (hit : X → Prop)
    (site : ∀ x ∈ S,hit x → Geometry.same (a*D+idx x) u) :
    (S.filter hit).card*2048 ≤ S.card*B := by
  let R := (range (L*D)).filter fun (j : ℕ) => Geometry.same (a*D+j) u
  have q : (S.filter hit).card ≤ (R ×ˢ range m).card := by
    apply card_le_card_of_injOn (fun x => (idx x,tag x))
    · intro x h
      obtain ⟨j,w⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (rangeIdx x j),site x j w⟩,
        mem_range.mpr (rangeTag x j)⟩
    intro x h y f
    exact inj (mem_filter.mp h).1 (mem_filter.mp f).1
  rw [card_product,card_range] at q
  apply le_trans (Nat.mul_le_mul_right _ q)
  rw [count,mul_right_comm R.card,mul_right_comm (L*D)]
  exact Nat.mul_le_mul_right _ (scaled a L B D s pow pos sep left right p)
#print axioms activeSite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
