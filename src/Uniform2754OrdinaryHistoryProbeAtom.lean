import Uniform2754OrdinaryHistoryProbeTerms
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


inductive Atom where
  | turn (t : ℕ)
  | pair (t : ℕ) (x : Site)
  | last (i : Fin 4)
  | cover (z : ℤ)

deriving DecidableEq

def tests : List Bool → ℕ → Site → Finset Atom
  | [],_,_ => ∅
  | b::ys,t,x => insert (.pair t (step x b)) (tests ys (t+1) (step x b))

variable (k : Fin 3) (j : ℕ) (r a : Ticket)

def fires : Atom → Prop
  | .turn i => directBit k r a i
  | .pair i x => Pair ((Event.path k a).site i) x
  | .last i => Masks.supplies (Event.terminal k a) (Event.terminal k r) i
  | .cover z => probe k j r a (.cover z)

def compileProbe : Probe → Finset Atom
  | .early i b => if i ≤ j then {.turn i,.pair (i+1) (step (Sibling (Event.path k r) i) b)} else ∅
  | .later i ys => if j ≤ i ∧ i<44 ∧ ys.length=45-i then
    insert (.turn i) (tests ys (i+1) (Sibling (Event.path k r) i)) else ∅
  | .last i => {.last i}
  | .cover z => {.cover z}

theorem testsHit (ys : List Bool) (t : ℕ) (x : Site) :
    branchHit (solo k a) () ys t x ↔ ∃ z ∈ tests ys t x,fires k j r a z := by
  induction ys generalizing t x with
  | nil => simp [branchHit,tests]
  | cons b ys ih =>
    rw [branchHit,tests,ih,exists_mem_insert]
    rfl

theorem probeHit (q : Probe) :
    probe k j r a q ↔ ∃ z ∈ compileProbe k j r q,fires k j r a z := by
  cases q with
  | early i b =>
    by_cases h : i ≤ j <;> simp [probe,compileProbe,h,fires]
  | later i ys =>
    rw [probe,compileProbe,testsHit k j r a]
    split
    · rename_i h
      simp [h.1,h.2.1,h.2.2,fires]
    simp
    tauto
  | last => simp [compileProbe,fires,probe]
  | cover => simp [compileProbe,fires]

#print axioms probeHit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
