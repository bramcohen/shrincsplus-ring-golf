import Uniform2754TransportBottomDriverOuterServicePrefix
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

def atQuery (q : Query) : Option Label :=
  let p := locate q
  let a := core c (ss p) p
  if h : ∃ y, a.actual U (ss p).fuel y then
    a.layout.target (a.menus U h.choose h.choose_spec) (addr q)
  else none
def nextLabel (s : Session sz) : Option Label :=
  match s.1 with
  | .ask q _ => if cached q s.2 = none then atQuery c ss U q else none
  | _ => none
def mark (i : Fin n) := nextLabel c ss U (snapshot c ss U d i.val) = some (Menu.label (d i))
def alive (j : ℕ) := flag (∀ i : Fin n, i.val < j → ¬mark c ss U d i)
theorem preservedAt (i : Fin n) (z : Menu.Answer) :
    alive c ss U (Function.update d i z) i.val = alive c ss U d i.val := by
  have e (j : Fin n) (h : j.val < i.val) :
      mark c ss U (Function.update d i z) j ↔ mark c ss U d j := by
    have hne : j ≠ i := by intro eq; subst j;omega
    unfold mark
    rw [unaffected c ss U d i z j.val h.le,Function.update_of_ne hne]
  exact congrArg flag (propext (forall_congr' fun j => forall_congr' fun h => not_congr (e j h)))

theorem targetRate (a : Option Label) :
    (∑ z : Menu.Answer, flag (a = some (Menu.label z))) / (2^256:ℚ) ≤ Menu.m := by
  cases a with
  | none => simpa [flag] using Menu.exact_limits.1
  | some v =>
    simp only [flag,Option.some.injEq,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have e : univ.filter (fun z => v = Menu.label z) = Menu.fiber v := by
      ext i; simp [Menu.fiber,eq_comm]
    rw [e]
    exact Menu.mass_le v
theorem stepDiff (i : Fin n) :
    alive c ss U d i.val - alive c ss U d (i.val+1) =
      alive c ss U d i.val * flag (mark c ss U d i) := by
  let P := fun j => mark c ss U d j
  have eq : (∀ j : Fin n, j.val < i.val+1 → ¬P j) ↔
      (∀ j : Fin n, j.val < i.val → ¬P j) ∧ ¬P i := by
    constructor
    · exact fun h => ⟨fun j hj => h j (by omega),h i (by omega)⟩
    intro h j hj
    by_cases e : j = i
    · exact e.symm ▸ h.2
    exact h.1 j (by omega)
  unfold P at eq
  unfold alive
  rw [eq]
  unfold flag
  split_ifs <;> norm_num <;> tauto
theorem intervalAt (j : ℕ) : 0 ≤ alive c ss U d j ∧ alive c ss U d j ≤ 1 := by
  unfold alive flag
  split <;> decide
theorem oneOutput (i : Fin n) :
    (fair n).ev (fun d => alive c ss U d i.val) -
      (fair n).ev (fun d => alive c ss U d (i.val+1)) ≤
    (fair n).ev (fun d => alive c ss U d i.val * Menu.m) := by
  rw [←Short2755.Primary.RootGame.sub,fair_ev,fair_ev]
  simp only [stepDiff]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [resample i (fun t => alive c ss U t i.val * flag (mark c ss U t i))]
  refine sum_le_sum ?_
  intro t _
  simp only [preservedAt,mark,unaffected c ss U t i _ i.val le_rfl,
    Function.update_self,←mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (targetRate _) (intervalAt c ss U t i.val).1
#print axioms oneOutput
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
