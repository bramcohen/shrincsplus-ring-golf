import Uniform2754TransportBottom
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
open Uniform2754.Calls
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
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
def Outside {B : Type} (f : Table → B) :=
 ∀ T U, (∀ k, ¬LocalKey k → T k = U k) → f T = f U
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
#print axioms outside_prepared
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
