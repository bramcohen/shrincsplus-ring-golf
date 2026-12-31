import MomentKeyTail
namespace Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open FitsCert Finset OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000


structure Failures where
  leaf : Finset P
  branch : Finset Branch
  suffix : Finset Tail
  top : Finset (Fin 412)

variable {K : Type} (keys : ProbComp K) (a : K → Failures)
def strong (x : Failures) := x.leaf.card ≤ 614407 ∧ x.branch.card ≤ 82 ∧
  x.suffix.card ≤ 2 ∧ x.top.card ≤ 0
def usable (x : Failures) := x.leaf.card ≤ 614407 ∧ x.branch.card ≤ 145 ∧
  x.suffix.card ≤ 12 ∧ x.top.card ≤ 5

def eps (b : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1/2^b:ℚ):ℝ)
theorem convertTail {p : ℝ≥0∞} {b : ℕ} (h : p * 2^b ≤ 1) : p ≤ eps b := by
  unfold eps
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_one,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inr (by finiteness))).mpr h

theorem either (p q : K → Prop) :
    Pr[fun x => ¬(p x ∧ q x) | keys] ≤ Pr[fun x => ¬p x | keys] + Pr[fun x => ¬q x | keys] := by
  rw [probEvent_eq_ev_ind,probEvent_eq_ev_ind,probEvent_eq_ev_ind,←expectedValue_add]
  apply expectedValue_mono_of_support
  intro x _
  by_cases hp : p x
  · by_cases h : q x <;> simp [hp,h,ind]
  · by_cases h : q x <;> simp [hp,h,ind]

structure Laws : Prop where
  h0 : Joint keys (fun x => (a x).leaf) (2^19-1) 110
  h1 : Joint keys (fun x => (a x).branch) (2^23-1) 58
  h2 : Joint keys (fun x => (a x).suffix) (2^28-1) 3
  h3 : Joint keys (fun x => (a x).top) (2^34-1) 1
  h4 : Joint keys (fun x => (a x).branch) (2^23-1) 121
  h5 : Joint keys (fun x => (a x).suffix) (2^28-1) 13
  h6 : Joint keys (fun x => (a x).top) (2^34-1) 6

theorem strongMass (law : Laws keys a) :
    Pr[fun x => ¬strong (a x) | keys] ≤ eps 24 := by
  unfold strong
  have t0 : Pr[fun x => ¬(a x).leaf.card ≤ 614407 | keys] ≤ eps 170 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=614408) law.h0 (by decide) (by decide) (by simp only [P,Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t1 : Pr[fun x => ¬(a x).branch.card ≤ 82 | keys] ≤ eps 60 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=83) law.h1 (by decide) (by decide) (by simp only [Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t2 : Pr[fun x => ¬(a x).suffix.card ≤ 2 | keys] ≤ eps 33 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=3) law.h2 (by decide) (by decide) (by simp only [Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t3 : Pr[fun x => ¬(a x).top.card ≤ 0 | keys] ≤ eps 25 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=1) law.h3 (by decide) (by decide) (by simp only [Fintype.card_fin]; decide +kernel))
  refine (either keys _ _).trans ((add_le_add t0 ((either keys _ _).trans
    (add_le_add t1 ((either keys _ _).trans (add_le_add t2 t3))))).trans ?_)
  unfold eps
  push_cast
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num
#print axioms strongMass

theorem usableMass (law : Laws keys a) :
    Pr[fun x => ¬usable (a x) | keys] ≤ eps 160 := by
  unfold usable
  have t0 : Pr[fun x => ¬(a x).leaf.card ≤ 614407 | keys] ≤ eps 170 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=614408) law.h0 (by decide) (by decide) (by simp only [P,Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t4 : Pr[fun x => ¬(a x).branch.card ≤ 145 | keys] ≤ eps 185 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=146) law.h4 (by decide) (by decide) (by simp only [Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t5 : Pr[fun x => ¬(a x).suffix.card ≤ 12 | keys] ≤ eps 166 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=13) law.h5 (by decide) (by decide) (by simp only [Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t6 : Pr[fun x => ¬(a x).top.card ≤ 5 | keys] ≤ eps 161 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=6) law.h6 (by decide) (by decide) (by simp only [Fintype.card_fin]; decide +kernel))
  refine (either keys _ _).trans ((add_le_add t0 ((either keys _ _).trans
    (add_le_add t4 ((either keys _ _).trans (add_le_add t5 t6))))).trans ?_)
  unfold eps
  push_cast
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num
#print axioms usableMass
end
end Short2755.Primary.RootGame.CellChoice.Build.KeyTail
-- probe orig032 1231
