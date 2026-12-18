import Alias29EnvelopeSum
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 17000
def rarePayment (u q b : ℕ) (z : Count) :=
  Integer.rare u q b z.k (Integer.memo (Integer.uniform u q (10-b))) * 2^reservePower z
theorem rareExpansion (u q b : ℕ) (z : Count) (h : 7 ≤ q-z.k) :
    dyad (rarePayment u q b z) =
    ∑ c ∈ range (outer (starts u b) z.k q),
      ∑ a ∈ range (inner (starts u b) z.k q c),
        if a+c<7 then 0 else 2^reservePower z * dyad (broadEntry u q b z.k a c) := by
  unfold rarePayment
  rw [mul_comm,dyadMul,Nat.cast_pow,Nat.cast_ofNat]
  unfold Integer.rare
  simp only [if_neg (not_lt.mpr h),dyadSum,mul_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  by_cases t : a+c<7
  · simp [t,dyad]
  simp only [t,false_or,if_false,broadEntry]
  rfl
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem rareBound (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (tag : ℕ → ℕ → Bool) (r : ℕ) (hh : validTag o.count.k tag) :
    (∑ c ∈ range 29, ∑ a ∈ range 29,
      if 7 ≤ a+c then normalizedEntry u b (Fintype.card H) o.count tag
        (price u (Fintype.card H) (b+1)) r a c else 0) ≤
    dyad (rarePayment u (Fintype.card H) b o.count) := by
  by_cases h : 7 ≤ Fintype.card H-o.count.k
  · rw [truncSum _ _ _ _ _ _ _ hq (fun a c => 7 ≤ a+c),rareExpansion _ _ _ _ h]
    refine sum_le_sum fun c hc => sum_le_sum fun a ha => ?_
    by_cases e : 7 ≤ a+c
    · rw [if_pos e,if_neg (not_lt.mpr e)]
      refine broadBound o hu hb hq _ _ _ _ ?_ ?_ (fun i => hh _ i (Or.inl (by omega)))
      · simp only [mem_range,inner] at ha;split_ifs at ha <;> omega
      · simp only [mem_range,outer] at hc;split_ifs at hc <;> omega
    simp [e,lt_of_not_ge e]
  refine le_trans (le_of_eq (b:=(0:ℚ)) ?_) (by unfold dyad;positivity)
  apply sum_eq_zero
  intro c _
  apply sum_eq_zero
  intro a _
  split
  · apply entryZero; omega
  rfl
#print axioms rareBound
end
end Short2755.Primary.RootGame.Alias29.Reentry
