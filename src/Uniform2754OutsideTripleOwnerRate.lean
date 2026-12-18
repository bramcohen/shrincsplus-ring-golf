import Uniform2754OutsideTripleOwnerUpper
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
open Finset Contacts Batch Function Tensor Repair Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 22000
variable {k : Fin 3} {t c : ℕ} {r z : Ticket}
set_option linter.constructorNameAsVariable false

theorem upper (hc : c < 6) (k : Fin 3) (r z : Ticket) :
    ((univ.filter (fun x => Units.depth k t r x = c)).filter
      (fun x => fixed k (t+10) x z)).card ≤ ceiling (Event.width k*2^(t+1+c)) := by
  let S := (univ.filter (fun x => Units.depth k t r x = c)).filter (fun x => fixed k (t+10) x z)
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    simp only [S,mem_filter,mem_univ,true_and] at hx
    refine le_trans ?_ (allSites_le (Event.width k) (t+1+c) ((Event.path k x).site (t+1+c)).val)
    apply card_le_card_of_injOn (key k (t+1+c))
    · intro y hy
      change y ∈ S at hy
      simp only [S,mem_filter,mem_univ,true_and] at hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [uniqueSite hc hx.2 hy.2 hx.1 hy.1]
      exact (endKey k (t+1+c) y).symm
    intro y hy w hw eq
    change y ∈ S at hy
    change w ∈ S at hw
    simp only [S,mem_filter,mem_univ,true_and] at hy hw
    exact keyUnique hc hy.2 hw.2 hy.1 hw.1 eq
  change S.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

theorem charge {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] (R : X → X → Prop)
    (W : X → ℚ) (nn : ∀ x,0 ≤ W x) (stable : ∀ x y,R x y → W x = W y)
    {D N : ℕ} (pos : 0<D) (lo : ∀ x,D ≤ (univ.filter (R x)).card)
    (hi : ∀ y,((univ.filter P).filter (fun x => R x y)).card ≤ N) :
    (∑ x, if P x then W x else 0) ≤ (N:ℚ)/D * ∑ y,W y := by
  rw [←sum_filter,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr pos),sum_mul]
  have lower (x : X) : W x * D ≤ ∑ y, if R x y then W y else 0 := by
    rw [←sum_filter]
    refine le_trans ?_ (sum_le_sum (s:=univ.filter (R x))
      (fun y hy => (stable x y (mem_filter.mp hy).2).le))
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lo x)) (nn x)
  refine (sum_le_sum (fun x _ => lower x)).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi y)) (nn y)

set_option linter.constructorNameAsVariable false in
theorem price (ht : t ≤ 11) (hc : c < 6) (k : Fin 3) (r : Ticket) (W : Ticket → ℚ)
    (nn : ∀ x,0 ≤ W x) (ok : ∀ x y,fixed k (t+10) x y → W x = W y) :
    (∑ x, if Units.depth k t r x = c then W x else 0) ≤
      (if 6 ≤ k.val+t+c then (ceiling (Event.width k*2^(t+1+c)):ℚ) /
        ((Event.width k*2^(t+10)/2049:ℕ):ℚ) else 0) * ∑ x,W x := by
  split
  · refine charge (fun x => Units.depth k t r x = c) (fixed k (t+10)) W nn ok ?_ (count k (by omega : t+10 ≤ 44))
      (upper hc k r)
    have lo : 16 ≤ Event.width k := by fin_cases k <;> decide +kernel
    have b := Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide : 0<2) (show 10 ≤ t+10 by omega))
    exact lt_of_lt_of_le (by decide : 0 < 16*2^10/2049) (Nat.div_le_div_right b)
  rename_i h
  rw [zero_mul]
  apply sum_nonpos
  intro x _
  split
  · rename_i z
    obtain ⟨u,_,a⟩ := Units.earlyDepth hc z
    exact False.elim (h a.2.1)
  exact le_rfl

#print axioms price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
