import Uniform2754TransportBottom
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
open Uniform2754.Calls
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550

/-- The low 16 bits of each non-ring class in SAMPLING.md. The owner root
0x0500 is deliberately absent. Its raw answers belong to the private search. -/
def leaf (q : ℕ) := q % 4096 = 1 ∨ q % 4096 = 0 ∨ q % 4096 = 256 ∨ q % 4096 = 2304
def initial (q : ℕ) := leaf q ∨ q = 2
def upper (q : ℕ) := q = 0x3200 ∨ q = 0x0200 ∨ q = 0x1200 ∨ q = 0x2200
def destination (q : ℕ) := ∃ i : Fin 4, q % 4096 = 4 + 256*i.val
def separateClass (q : ℕ) := initial q ∨ upper q ∨ q = 3 ∨ q = 0x0600 ∨ destination q

def selector (k : Cell) := k.val % 65536
theorem admissible {q} (h : separateClass q) : q % 256 ≠ 231 ∧ q ≠ 0x0500 := by
  rcases h with ((h|h)|h|h|h|⟨i,h⟩)
  · unfold leaf at h
    omega
  · omega
  · unfold upper at h
    omega
  · omega
  · omega
  · omega

theorem ring_tag (r : Wire.Ring) : r.packet % 256 = 231 := by
  unfold Wire.Ring.packet
  omega
theorem root_tag (r : Wire.Root) : r.packet % 65536 = 0x0500 := by
  unfold Wire.Root.packet
  omega

theorem outside {k : Cell} (h : separateClass (selector k)) : ¬LocalKey k := by
  obtain ⟨hr,ho⟩ := admissible h
  unfold selector at hr ho
  rintro (⟨r,e⟩|⟨r,e⟩)
  · have m := ring_tag r
    rw [e] at m
    omega
  · exact ho (e ▸ root_tag r)

theorem earlier_nonring {k : Cell} (h : separateClass (selector k) ∨ selector k = 0x0500) :
    Earlier k := by
  apply earlier_byte
  have e : selector k % 256 ≠ 231 := by
    rcases h with h|h
    · exact (admissible h).1
    · rw [h];decide
  unfold selector at e
  omega

/-- All high bits are free in every class. This covers every instantiation of
the salt, frame, leaf, gate and upper-search payloads. -/
def withHeader (q : Fin 65536) (high : Fin (2^496)) : Cell :=
  ⟨q.val + high.val*65536,by omega⟩
theorem outside_header (q : Fin 65536) (high : Fin (2^496)) (h : separateClass q.val) :
    ¬LocalKey (withHeader q high) := by
  apply outside
  simpa [selector,withHeader,Nat.mod_eq_of_lt q.isLt] using h

/-- Distinguish mathematical disjointness from the choice of what to expose. -/
def Outside {B : Type} (f : Table → B) :=
  ∀ T U, (∀ k, ¬LocalKey k → T k = U k) → f T = f U

theorem independent_external {B : Type} {f : Table → B} (h : Outside f) : External f := by
  intro T U e
  apply h
  intro k outside
  exact e k (fun b i eq => outside (.inl ⟨Wire.quarter i.1 i.2.1 i.2.2
    (encode (b i.1 i.2.1 false)) (encode (b i.1 i.2.1 true)),congrArg Fin.val eq⟩))

abbrev Keys (cls : ℕ → Prop) := {k : Cell // cls (selector k)}
def env (cls : ℕ → Prop) (T : Table) (i : Keys cls) := T i.val

theorem outside_env (cls : ℕ → Prop) (sub : ∀ q, cls q → separateClass q) : Outside (env cls) := by
  intro T U e
  funext i
  exact e i.val (outside (sub _ i.property))

theorem initial_env : Outside (env initial) := outside_env initial (fun _ h => .inl h)
theorem broad_env : Outside (env separateClass) := outside_env separateClass (fun _ h => h)

abbrev Preparation := Draw × (Keys initial → Answer)
def prepared (T : Table) : Preparation := (draw T,env initial T)
theorem outside_prepared : Outside prepared := by
  intro T U agree
  refine Prod.ext ?_ (initial_env T U agree)
  funext p j i d x y
  exact agree (packet p j i d x y) (separate p j i d x y)

def condition {B : Type} (f : Table → B) (test : B → Prop) : Finset Table :=
  univ.filter fun t => test (f t)
theorem outside_condition {B : Type} {f : Table → B} (h : Outside f) (test : B → Prop) :
    MeasurableOn (fun k => ¬LocalKey k) (condition f test) := by
  intro T U e
  simp only [condition,mem_filter,mem_univ,true_and,h T U e]

#print axioms outside_prepared
#print axioms outside_header
#print axioms outside_condition
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
