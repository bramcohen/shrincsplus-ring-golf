import Uniform2754OrdinaryGuardedPlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 13500
variable {H : Type} [Fintype H] [DecidableEq H]


section
variable {S : Finset H} {f : H → ℕ} {k : ℕ}
def actualDraw (S : Finset H) (f : H → ℕ) (k : ℕ) (F : Finset H → ℕ → ℚ) :=
  ∑ i ∈ S,((min (f i) k:ℕ):ℚ) / k * F (S.erase i) (k-f i)

theorem actualPaid (paid : k ≤ ∑ i ∈ S,f i) (pos : 0<k)
    {F : Finset H → ℕ → ℚ} (next : ∀ V ⊆ S,∀ r,r ≤ ∑ i ∈ V,f i → 1 ≤ F V r) :
    1 ≤ actualDraw S f k F := by
  have l : (1:ℚ) ≤ (∑ i ∈ S,(min (f i) k : ℕ) : ℕ) / (k:ℚ) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast clipSum f k paid
  rw [Nat.cast_sum,sum_div] at l
  refine l.trans (sum_le_sum fun i hi => ?_)
  refine le_mul_of_one_le_right (by positivity) (next _ (erase_subset ..) _ ?_)
  have := sum_erase_add _ f hi
  omega

end
/-- A strategy sees the remaining credit ceiling and invoice. It can
    stop, draw one witness proportionally or collect an entire top class. -/
def exactCredit (rule : ℕ → ℕ → Move) (f : H → ℕ) :
    ℕ → ℕ → Finset H → ℕ → ℚ
  | 0,_,_,_ => 1
  | n+1,h,S,k =>
    if k=0 then 1 else
    match rule h k with
    | .stop => 1
    | .draw => actualDraw (S.filter fun i => f i ≤ h) f k (exactCredit rule f n h)
    | .split c =>
      if k ≤ c*h then topMass S f h k c (exactCredit rule f n (lower h))
      else 1

theorem exactCreditPaid (rule : ℕ → ℕ → Move) (f : H → ℕ)
    (support : ∀ i, f i ∈ levels) (n h : ℕ) (S : Finset H) (k : ℕ) :
    0 ≤ exactCredit rule f n h S k ∧
    (k ≤ ∑ i ∈ S,f i → (∀ i ∈ S,f i ≤ h) → 1 ≤ exactCredit rule f n h S k) := by
  induction n generalizing h S k with
  | zero => simp [exactCredit]
  | succ n ih =>
    rw [exactCredit]
    split
    · simp
    rename_i pos
    split
    · simp
    · constructor
      · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (ih h _ (k-f i)).1
      intro p bounded
      rw [filter_true_of_mem bounded]
      exact actualPaid p (Nat.pos_of_ne_zero pos) fun V v r pay =>
        (ih h V r).2 pay fun i hi => bounded i (v hi)
    split
    · rename_i cap
      constructor
      · apply sum_nonneg
        intro V _
        split
        · exact zero_le_one
        exact (ih _ _ _).1
      intro p bounded
      exact splitPaid p cap bounded (fun V r => (ih _ _ _).1) fun V _ r pay v =>
        (ih _ V r).2 pay fun i hi => below (support i) (v i hi)
    simp

#print axioms exactCreditPaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
open Contacts Finset Partial Partial.Flex Partial.Flex.Wide.History2754
open Partial.Flex.Full2754.Positive
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path}
    {q z : ℕ} {d : Fin 4}


theorem exactCreditPlan (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : possible a w d) (rule : ℕ → ℕ → Move) (depth : ℕ) :
    let i := 28+d.val
    (∃ s : H → ℕ, 1 ≤ Partial.Flex.Wide.History2754.exactCredit rule s depth 254 univ (need q z (i+1) 512) ∧
      ∀ b, 0 < s b → ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ ∃ x, markAt (a b) w i j x ∧
        x < size j ∧ s b = Wave.amount 512 10 j x - 2) ∨
    (∃ r, markAt (a r) w i 0 0 ∧ ∃ s : H → ℕ,
      1 ≤ Partial.Flex.Wide.History2754.exactCredit rule s depth 254 (univ.erase r)
        (256-Wave.window q z (36-(i+1)) 256-q*2) ∧
      ∀ b, 0 < s b → ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ stripHit (a b) w i j (s b)) := by
  rcases obtainRoster hq v e with ⟨s,pay,m⟩|⟨r,m,s,pay,h⟩
  · have ok : ∀ b, s b ∈ levels := by
      intro b
      by_cases hb : 0 < s b
      · obtain ⟨j,l,u,x,hit,bx,eq⟩ := m b hb
        rw [eq]
        exact (supported l u hit.1 bx).1
      rw [show s b = 0 by omega]
      decide
    refine Or.inl ⟨s,(exactCreditPaid rule s ok depth 254 _ _).2 pay ?_,m⟩
    intro b _
    by_cases hb : 0 < s b
    · obtain ⟨j,l,u,x,hit,bx,eq⟩ := m b hb
      rw [eq]
      exact nearCap l u hit.1 bx
    omega
  have ok : ∀ b, s b ∈ levels := by
    intro b
    by_cases hb : 0 < s b
    · obtain ⟨j,l,u,x,_,xl,xu,eq⟩ := (h b hb).2
      rw [eq]
      exact (supported l u xl.le xu).2
    rw [show s b = 0 by omega]
    decide
  have zero : s r = 0 := Nat.eq_zero_of_not_pos fun hr => (h r hr).1 rfl
  rw [←add_sum_erase _ _ (mem_univ r),zero,zero_add] at pay
  refine Or.inr ⟨r,m,s,(exactCreditPaid rule s ok depth 254 _ _).2 pay ?_,?_⟩
  · intro b _
    by_cases hb : 0 < s b
    · obtain ⟨j,_,_,x,_,_,_,eq⟩ := (h b hb).2
      exact eq.le.trans (farCap j x)
    omega
  intro b hb
  obtain ⟨j,l,u,x,t,xl,xu,eq⟩ := (h b hb).2
  exact ⟨j,l,u,x,xl,xu,t,eq.symm⟩
#print axioms exactCreditPlan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
