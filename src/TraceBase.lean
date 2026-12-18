import Marks
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def lowPos (v : Path) := pos 16 (tag v 0) 13 2
def wanted (x : Phys) := lowPos (liftPath x)
def other (x : Phys) := endpoint 16 (liftPath x) 13 1
def lastBit (v : Path) := Whole2049.bit (tag v 0) (code 16 13) 2
def exactEnd (x : Phys) (v : Path) := lowPos v = wanted x ∨ lowPos v = other x
def nearEnd (x : Phys) (v : Path) :=
  lowPos v%256=wanted x%256 ∨ lowPos v%256=other x%256

def child (a : Token) := (2*a.1.val+a.2.val)%2049
def sibling (a : Token) := (2*a.1.val+(1-a.2.val))%2049
def touch (a t : Token) :=
  a.1 = t.1 ∨ child a = child t ∨ child a = sibling t ∨ sibling a = sibling t

def taps (x : Phys) (v : Path) (n : ℕ) : Option Token :=
  if (n<43 ∧ touch (edge v n) (edge (liftPath x) n)) ∨ (n=43 ∧ exactEnd x v)
    then some (edge v n) else none

def echo (x : Phys) (v : Path) : Option (ℕ × ℕ) :=
  if exactEnd x v then none else
  if lowPos v%256=wanted x%256 then some (wanted x,lastBit v) else
  if lowPos v%256=other x%256 then some (other x,lastBit v) else none

structure Trace where
  same : Bool
  seq : Track.Tape
  endAlias : Option (ℕ × ℕ)
def trace (x : Phys) (v : Path) : Trace :=
  ⟨decide (v.1.val%16=x.1.val),taps x v,echo x v⟩
def profile (x : Phys) (t : Trace) := pattern x t.same t.seq

theorem traceReal (x : Phys) (v : Path) : realizes v (profile x (trace x v)) := by
  apply prefixMarks
  intro n a h
  change taps x v n = some a at h
  rw [taps] at h
  split at h
  · exact Option.some.inj h
  · contradiction

#print axioms traceReal
end
end Short2755.Primary.Trio.Track
