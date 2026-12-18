import Alias29ColumnKernel
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
variable {A B C : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (π : A → B) (b : B) (nextDraw : A → ProbComp (Option C))
def collect : ProbComp (Option C) :=
  if h : Nonempty (Column.pre π b) then
    letI := h
    Counter92.uniform (Column.pre π b) >>= fun x => nextDraw x.1
  else pure none

theorem collect_mem (y : C) (hy : some y ∈ support (collect π b nextDraw)) :
    ∃ x, π x = b ∧ some y ∈ support (nextDraw x) := by
  unfold collect at hy
  split at hy
  · rw [mem_support_bind_iff] at hy
    obtain ⟨x,_,e⟩ := hy
    exact ⟨x.1,(Finset.mem_filter.mp x.2).2,e⟩
  · simp at hy

theorem collect_pay (v : Option C → ℝ≥0∞) (v0 : v none = 0) (f : A → ℚ)
    (nn : ∀ a, 0 ≤ f a)
    (e : ∀ a, expectedValue (nextDraw a) v = ENNReal.ofReal (f a : ℝ)) :
    expectedValue (collect π b nextDraw) v = ENNReal.ofReal (Column.cost π f b : ℝ) := by
  unfold collect
  split
  next h =>
    letI := h
    rw [expectedValue_bind]
    refine Eq.trans (b := expectedValue (Counter92.uniform (Column.pre π b))
      (fun x => ENNReal.ofReal (f x.1 : ℝ))) ?_ ?_
    · exact congrArg (expectedValue _) (funext (fun x => e x.1))
    rw [Counter92.uniformMean (fun x : Column.pre π b => f x.1) (fun x => nn _)]
    unfold umean Column.cost
    rw [Fintype.card_coe,← Finset.sum_attach (Column.pre π b) f]
    rfl
  next h =>
    have emp : Column.pre π b = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun e =>
      h (by obtain ⟨a,ha⟩ := e; exact ⟨⟨a,ha⟩⟩)
    simp only [Column.cost,emp,Finset.sum_empty,zero_div,Rat.cast_zero,ENNReal.ofReal_zero,expectedValue_pure,v0]
#print axioms collect_pay
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
