import Uniform2754ChainLateProofMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def dated (t r : ℕ) (d : ℤ) := min (baseFee t r * priorFee d) (2^(11-(t-r)))

theorem datedOnce {H : Type} {w : Path} {p : Tapes H} {i height : ℕ} {xs : List (Cover.Mark H)}
    (e : Cover.Complete (siblingFrame w i) p (i+1) height xs) (hh : height≤11)
    (s : Finset H) (z : H → Cover.Mark H) (r : H → ℕ) (d : H → ℤ) (inner : H)
    (marks : ∀ a ∈ s, z a ∈ xs ∧ (z a).key=a)
    (valid : ∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ s, r a=i+1 → d a=1 → a=inner) :
    (∏ a ∈ s, 2^(11-(i+1-r a+(z a).i))) ≤
      (∏ a ∈ s, dated (i+1) (r a) (d a)) * (if 11≤xs.length then 2 else 1) := by
  let cheap := fun a => baseFee (i+1) (r a) * priorFee (d a) ≤ 2^(11-(i+1-r a))
  have g := once e hh (s.filter cheap) z r d inner
    (fun a ha => marks a (mem_filter.mp ha).1) (fun a ha => valid a (mem_filter.mp ha).1)
    (fun a ha => site a (mem_filter.mp ha).1) (fun a ha => unique a (mem_filter.mp ha).1)
  rw [←prod_filter_mul_prod_filter_not s cheap,←prod_filter_mul_prod_filter_not s cheap (fun a => dated (i+1) (r a) (d a)),mul_right_comm _ _ (if 11≤xs.length then 2 else 1)]
  apply Nat.mul_le_mul
  · refine g.trans_eq (congrArg (· * _) (prod_congr rfl ?_))
    exact fun a ha => (min_eq_left (show cheap a from (mem_filter.mp ha).2)).symm
  · apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro a ha
    rw [dated,min_eq_right (le_of_not_ge (show ¬cheap a from (mem_filter.mp ha).2))]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def datedRate (i : ℕ) (U C : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (a : Fin n) : ℚ :=
  if a∈C then 2 else if a∈U then 1 else dated (i+1) (r a) (d a)
theorem datedPrice (i : ℕ) (R U C : Finset (Fin n)) (d₁ : Disjoint U R)
    (d₂ : Disjoint C (R ∪ U)) (r : Fin n → ℕ) (d : Fin n → ℤ) (g : ℚ) (one : 1≤g) :
    (((∏ a ∈ R, dated (i+1) (r a) (d a) : ℕ) : ℚ) / 2048^R.card) *
        (g/2048)^U.card * (2/2048)^C.card ≤
    ∏ a ∈ R ∪ U ∪ C, datedRate i U C r d a * (g/2048) := by
  rw [prod_union d₂.symm,prod_union d₁.symm]
  have pos : 0≤g := by linarith
  have ub (a : Fin n) (ha : a∈U) : datedRate i U C r d a=1 := by
    have e := Finset.disjoint_right.mp d₂ (mem_union_right R ha)
    simp [datedRate,e,ha]
  have rb (a : Fin n) (ha : a∈R) : datedRate i U C r d a =
      ((dated (i+1) (r a) (d a):ℕ):ℚ) := by
    have e := Finset.disjoint_right.mp d₂ (mem_union_left U ha)
    simp [datedRate,e,Finset.disjoint_right.mp d₁ ha]
  have cb (a : Fin n) (ha : a∈C) : datedRate i U C r d a=2 := by simp [datedRate,ha]
  simp only [prod_mul_distrib,prod_const,prod_congr rfl rb,prod_congr rfl ub,
    prod_congr rfl cb,one_pow,one_mul,Nat.cast_prod]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul _ le_rfl (by positivity) (by positivity)
    rw [div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)) (by positivity)
  · rw [←mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
#print axioms datedOnce
#print axioms datedPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
