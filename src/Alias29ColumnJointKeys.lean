import Alias29ColumnOracle
import Alias29ColumnReseed
namespace Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind probEvent_eq_ev_ind)
open scoped ENNReal Classical
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 700000
variable {D : Finset Query} {A : Type} [Fintype A]

structure Test (bad : (D → Ans) → Finset A) (d : Nat) (i : A) where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  p : Placement D J
  other : ∀ x v j, j ≠ i → j ∈ bad (p.install x v) → j ∈ bad x
  one : ∀ x, umean (J → Ans) (fun v => if i ∈ bad (p.install x v) then 1 else 0) * d ≤ 1

def flag (bad : (D → Ans) → Finset A) (s : Finset A) (x : D → Ans) : ℚ :=
  if s ⊆ bad x then 1 else 0

theorem avg_le {T : Type} [Fintype T] {f g : T → ℚ} (e : ∀ x, f x ≤ g x) :
    umean T f ≤ umean T g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => e i)) (by positivity)

variable {d : Nat} {bad : (D → Ans) → Finset A}
theorem single {s : Finset A} {i : A} (hi : i ∉ s) (test : Test bad d i) :
    umean (D → Ans) (flag bad (insert i s)) * d ≤ umean (D → Ans) (flag bad s) := by
  letI := test.finite
  letI := test.dec
  rw [test.p.refresh,←umean_mul_right]
  apply avg_le
  intro x
  by_cases h : s ⊆ bad x
  · rw [flag,if_pos h]
    refine le_trans (mul_le_mul_of_nonneg_right (avg_le ?_) (by positivity)) (test.one x)
    intro v
    simp only [flag,insert_subset_iff]
    by_cases a : i ∈ bad (test.p.install x v) <;> simp [a]
    split <;> norm_num
  · rw [flag,if_neg h]
    have e : ∀ v, flag bad (insert i s) (test.p.install x v) = 0 := by
      intro v
      apply if_neg
      intro g
      apply h
      intro j hj
      exact test.other x v j (fun he => hi (he ▸ hj)) (g (mem_insert_of_mem hj))
    simp only [e,umean_const,zero_mul,le_refl]

theorem simultaneous (tests : ∀ i, Test bad d i) (s : Finset A) :
    umean (D → Ans) (flag bad s) * (d:ℚ)^s.card ≤ 1 := by
  letI : DecidableEq A := Classical.typeDecidableEq A
  induction s using Finset.induction_on with
  | empty =>
    have emp : flag bad ∅ = fun _ => 1 := by funext x; simp [flag]
    rw [emp,umean_const,card_empty,pow_zero,mul_one]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (single hi (tests i)) (by positivity)).trans ih

theorem joint (f : Seed D → Finset A) (hd : 0 < d)
    (tests : ∀ sk i, Test (fun t => f (sk,t)) d i) (k : Nat) :
    Joint (original D) f d k := by
  intro s hs
  subst k
  rw [probEvent_eq_ev_ind,original,expectedValue_bind]
  have hpos : 0 < (d:ℝ≥0∞)^s.card := by positivity
  apply (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inr (by finiteness))).mp
  apply expectedValue_le_of_le
  intro sk
  let bad' := fun t => f (sk,t)
  have hf : ∀ x, 0 ≤ flag bad' s x := by intro x;unfold flag; split <;> norm_num
  have eq : (fun x => ind (s ⊆ f (sk,x))) =
      fun x => ENNReal.ofReal (flag bad' s x:ℝ) := by
    funext x
    by_cases h : s ⊆ f (sk,x) <;> simp [ind,flag,bad',h]
  simp only [expectedValue_bind,expectedValue_pure]
  rw [eq,tableMean _ _ hf]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inr (by finiteness))).mpr
  have r := (Rat.cast_le (K:=ℝ)).mpr (simultaneous (tests sk) s)
  rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one] at r
  have e := ENNReal.ofReal_le_ofReal r
  rw [ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (umean_nonneg hf)),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_one] at e
  exact e

#print axioms simultaneous
#print axioms joint
end
end Alias29.Shortage.Keys
