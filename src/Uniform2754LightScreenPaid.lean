import Alias29ColumnHandler

/-! UNTESTED. First charged call of the signer, from premises named in the statement.

`usedAt h sk m` counts the hash calls on the answer path `h` of the machine signing program. The machine signer is a RISC-V image, so no bound is read off the code
here. The route is the one used for the public security statement: an ideal program `ideal .sign` with fewer calls than the machine run (`fund`, as in the direct security
theorem), and a root that begins with a hash query (`first`, the salt query of the signing plan). Both are premises, for every key and message and every answer function; the
lower bound is a count on the syntactic tree along the answer path, so it holds on every path, also on paths whose output is none. Nothing is inferred from successful
signatures. Whether `fund` and `first` hold for the actual plan is not shown here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Images _root_.Alias29.Contest

/-- UNTESTED. A program that begins with a hash query has at least one counted call. -/
theorem calls_query_bind_pos {α : Type} (h : Hash) (q : Query) (f : BitVec 256 → OracleComp HashSpec α) :
    1 ≤ calls h (hQuery q >>= f) := by
  rw [calls_bind, calls_hQuery]
  exact Nat.le_add_right _ _

/-- UNTESTED. The counted calls of the machine signing program are those of the machine run. -/
theorem usedAt_eq_run (h : Hash) (sk : SecretKey) (m : Message) :
    usedAt h sk m = calls h (candidate.run .sign (sk,m)) := by
  unfold usedAt machinePrograms
  rw [calls_map]

/-- UNTESTED. With an ideal signer that is charged no more than the machine and begins with a hash query, every message is charged at least one call. -/
theorem usedAt_pos (ideal : Programs candidate.sizes)
    (fund : ∀ (h : Hash) (sk : SecretKey) (m : Message),
      calls h (ideal .sign (sk,m)) ≤ calls h (candidate.run .sign (sk,m)))
    (first : ∀ (sk : SecretKey) (m : Message), ∃ q f, ideal .sign (sk,m) = hQuery q >>= f)
    (h : Hash) (sk : SecretKey) : ∀ m, 1 ≤ usedAt h sk m := by
  intro m
  obtain ⟨q,f,e⟩ := first sk m
  rw [usedAt_eq_run]
  refine le_trans ?_ (fund h sk m)
  rw [e]
  exact calls_query_bind_pos h q f

#print axioms usedAt_pos
end Short2755.Primary.RootGame.Alias29.External.Projection
