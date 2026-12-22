import Uniform2754IncompleteD1MaskApply
import Uniform2754IncompleteD1RouteSort

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (Scatter)
set_option Elab.async false

structure RouteAudit where
  source : List Marks
  dest : List Marks
  phase : ℕ
  bucket : ℕ
  keep : ℕ
  check : Check
  shifts : List Scatter

namespace RouteAudit
variable (a : RouteAudit)

def paths (i : ℕ) := maskRoutes a.phase a.bucket a.keep a.check (a.source.getD i {})
def index (m : Marks) := a.dest.idxOf (routeSorted m)
def selector (j : ℕ) := a.shifts.getD j ⟨0,0,0,0⟩

def valid :=
  decide (Scatter.weightSum a.shifts.length a.selector < 2^12) &&
  Scatter.check 12 a.shifts.length a.selector (fun i => (a.paths i).map a.index) a.source.length &&
  (List.range a.source.length).all (fun i => (a.paths i).all fun m =>
    decide (a.index m < a.dest.length ∧ a.dest.getD (a.index m) {} = routeSorted m))

theorem found (ok : a.valid = true) (i : ℕ) (hi : i < a.source.length)
    (m : Marks) (hm : m ∈ a.paths i) :
    a.index m < a.dest.length ∧ a.dest.getD (a.index m) {} = m.sort := by
  rw [valid,Bool.and_eq_true] at ok
  rw [←routeSortedEq]
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)) m hm)

def table (ok : a.valid = true) : MaskLookup a.source.length a.paths where
  size := a.dest.length
  index := a.index
  selectors := a.selector
  count := a.shifts.length
  bits := 12
  pos := by decide
  room := by
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1
  checked := by
    rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ok.1.2
  inside := fun i hi m hm => (a.found ok i hi m hm).1

#print axioms found
#print axioms table
end RouteAudit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
