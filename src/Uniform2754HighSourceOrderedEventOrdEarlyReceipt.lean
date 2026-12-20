import Uniform2754HighSourceOrderedEventOrdEarlyAlign
import Uniform2754HighSourceOrderedEventOrdEarlyGuards
import Uniform2754HighSourceOrderedEventOrdEarlyTransfers

/-! Natural-valued factor inputs, independent of the original path.
The coordinate names and edge bounds can be checked separately. -/
namespace Uniform2754.EarlyReplay

structure Receipt where
  nodes : List (Gate.Node × ℕ)
  steps : List Scan.Input
  tests : List Guard

namespace Receipt

def tables (x : Receipt) (k : ℕ) :=
  (x.nodes.map (fun p => Gate.table k p.2 p.1) ++ x.steps.map Scan.Input.factor) ++
    x.tests.map (Guard.factor k)

def checks (x : Receipt) (k : ℕ) (a : Expr) (order : List ℕ) : Bool :=
  let ts := x.tables k
  sortIds order == List.range ts.length && align (reorder ts order) a.factors

theorem bound {k : ℕ} {x : Receipt} {a : Expr} {order : List ℕ}
    (h : x.checks k a order) (u : Env) :
    normalized k u (x.tables k) ≤ normalized k u a.factors := by
  simp only [checks,Bool.and_eq_true,beq_iff_eq] at h
  exact aligned_bound k u _ _ order h.1 h.2

#print axioms bound
end Receipt
end Uniform2754.EarlyReplay
