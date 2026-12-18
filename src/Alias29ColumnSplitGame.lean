import Alias29ColumnSplit
import Alias29ColumnEager
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000

attribute [local irreducible] footprint
theorem agree {α : Type} (p : OracleComp World α) (h g : Hash)
    (inside : ∀ q ∈ footprint p, h q = g q) :
    simulateQ (fixed h) p = simulateQ (fixed g) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    have hk (x : World.Range q) : ∀ i ∈ footprint (k x), h i = g i := by
      intro i hi
      apply inside
      cases q with
      | inl n => exact (mem_footprint_query_inl n k i).mpr ⟨x,hi⟩
      | inr y => exact (mem_footprint_query_inr y k i).mpr (Or.inr ⟨x,hi⟩)
    have eq : fixed h q = fixed g q := by
      cases q with
      | inl n => rfl
      | inr a => exact congrArg (fun y : BitVec 256 => (pure y : ProbComp (BitVec 256))) (inside a ((mem_footprint_query_inr a k a).mpr (Or.inl rfl)))
    rw [simulateQ_bind,simulateQ_bind,simulateQ_spec_query,simulateQ_spec_query,eq]
    exact bind_congr fun x => ih x (hk x)

theorem through (dec : BitVec 256 → Option Answer) (D : Finset Query)
    (player : Player) (ok : Experiment.domain (machinePrograms candidate) player ⊆ D) :
    𝒮[experiment (machinePrograms candidate) player] =
      𝒮[SH dec D >>= fun h => runFixed h (game (machinePrograms candidate) player) 0] := by
  let p := count (game (machinePrograms candidate) player) 0
  rw [experiment,← shared_count_eq_counted,shared_eager _ D ok]
  have e := hash_split dec D (fun h => simulateQ (fixed h) p) (fun h g e =>
    by rw [agree p h g (fun q hq => e q (ok hq))])
  simpa only [SH,bind_assoc,pure_bind] using e
#print axioms through
end Short2755.Primary.RootGame.Alias29.External.Projection
