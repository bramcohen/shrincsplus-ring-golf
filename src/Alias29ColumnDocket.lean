import Alias29ColumnCollect
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open scoped ENNReal Classical
open _root_.Alias29.Shortage (Ans)
noncomputable section
set_option maxHeartbeats 510000
set_option maxRecDepth 5000
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 10000
local instance : Nonempty Column.Root := ⟨⟨0,by decide +kernel⟩⟩
abbrev EntryFor (J : Type) := (J → Ans) × Ans
abbrev Entry := EntryFor Sites
variable {J : Type} [Fintype J]
def rootsDraw (v : J → Ans) : ProbComp (Option (EntryFor J)) :=
  Counter92.uniform Column.Root >>= fun r => collect Column.reduce r fun a => pure (some (v,a))
def rowDraw (w : Column.Table J) := collect (Column.map Column.decode) w rootsDraw
def rawFee (f : (J → Ans) → Ans → ℚ) (out : Option (EntryFor J)) : ℝ≥0∞ :=
  match out with
  | none => 0
  | some p => ENNReal.ofReal (f p.1 p.2:ℝ)
variable (f : (J → Ans) → Ans → ℚ) (nn : ∀ v a, 0 ≤ f v a)
include nn in
theorem root_pay (v : J → Ans) :
    expectedValue (rootsDraw v) (rawFee f) = ENNReal.ofReal (Column.rootCost f v : ℝ) := by
  unfold rootsDraw Column.rootCost
  rw [expectedValue_bind,←Counter92.uniformMean _ (Column.positive _ _ (nn v))]
  apply congrArg (expectedValue (Counter92.uniform Column.Root))
  funext r
  refine collect_pay Column.reduce r _ (rawFee f) rfl (f v) (nn v) ?_
  intro a
  rw [expectedValue_pure]
  rfl
include nn in
theorem row_pay (w : Column.Table J) :
    expectedValue (rowDraw w) (rawFee f) = ENNReal.ofReal (Column.score f w : ℝ) :=
  by
    unfold rowDraw Column.score
    refine collect_pay (Column.map (J:=J) Column.decode) w rootsDraw (rawFee f) ?_
      (Column.rootCost f) ?_ ?_
    · rfl
    · exact Column.rootNN f nn
    · exact root_pay f nn

theorem row_live (w : Column.Table J) (v : J → Ans) (a : Ans)
    (hy : some (v,a) ∈ support (rowDraw w)) : Column.map Column.decode v = w := by
  obtain ⟨v',e,he⟩ := collect_mem _ _ _ _ hy
  rw [rootsDraw,mem_support_bind_iff] at he
  obtain ⟨r,_,h⟩ := he
  obtain ⟨a',_,hh⟩ := collect_mem _ _ _ _ h
  simp only [support_pure,Set.mem_singleton_iff,Option.some.injEq,Prod.mk.injEq] at hh
  rw [hh.1,e]
#print axioms row_live
#print axioms row_pay
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
