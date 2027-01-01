import ReaderMeasureMove2752
import ReaderMeasureOrdered2752

/-! Unused chain words do not move the true addresses.
See ReaderMeasureSpace2752, Chain complement stability. -/
namespace Uniform2752.Reader.Prep.Measure.Chain
open ShrincsGolf OracleComp Uniform2752.Reader.Program
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {β : Type} (cls : Query → Option ℕ) (dflt : Query)
    (p : OracleComp HashSpec β) (n : ℕ)
    (ord : ∀ x, Ordered cls 0 (queryList x p))
    (len : ∀ x, (classified cls (queryList x p)).length = n)

variable (x y : Table) (words : ∀ k, k < n → x ((ofProgram cls dflt p n ord len).d0 k) = y ((ofProgram cls dflt p n ord len).d0 k))
    (away : ∀ q ∈ queryList ((ofProgram cls dflt p n ord len).placeUpTo n x) p, cls q = none → x q = y q)
include words away

theorem trace_eq : queryList ((ofProgram cls dflt p n ord len).placeUpTo n x) p = queryList ((ofProgram cls dflt p n ord len).placeUpTo n y) p := by
  let w := fun j => x ((ofProgram cls dflt p n ord len).d0 j)
  refine same cls w _ _ p (fed cls w dflt p n ord len x (fun _ _ => rfl))
    (fed cls w dflt p n ord len y (fun k h => (words k h).symm)) ?_
  intro q hq e
  have off (j : ℕ) (_ : j < n) : (ofProgram cls dflt p n ord len).cls q ≠ some j := by
    change cls q ≠ some j
    simp [e]
  rw [(ofProgram cls dflt p n ord len).placed_off n x q off,(ofProgram cls dflt p n ord len).placed_off n y q off]
  exact away q hq e

theorem stable :
    (ofProgram cls dflt p n ord len).permutation x = (ofProgram cls dflt p n ord len).permutation y := by
  let s := ofProgram cls dflt p n ord len
  have e (k : ℕ) : s.tp k (s.placeUpTo s.n x) = s.tp k (s.placeUpTo s.n y) := by
    change kth cls dflt p k (s.placeUpTo n x) = kth cls dflt p k (s.placeUpTo n y)
    unfold kth
    rw [trace_eq cls dflt p n ord len x y words away]
  apply Equiv.ext
  intro q
  change s.move x q = s.move y q
  simp only [Schedule.Sched.move,Schedule.Sched.turn,e]

#print axioms trace_eq
#print axioms stable
end
end Uniform2752.Reader.Prep.Measure.Chain
