import Signal
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def groupedEvent (p : Pattern) (y b : ℕ) : Event :=
  if e : p.rest=2*(p.rest/2) then
    if p.marks = [] → p.same=true then
      finalBit p (p.rest/2) (finish p.start p.marks) y b e
    else unmarked y b
  else ordinary p

def event (x : Phys) (t : Trace) : Event :=
  match t.endAlias with
  | none => ordinary (profile x t)
  | some (y,b) => groupedEvent (profile x t) y b

theorem markedEvent (x : Phys) (v : Path) :
    wire v ∈ (event x (trace x v)).paths := by
  have m := traceReal x v
  unfold event
  cases e : (trace x v).endAlias with
  | none => exact Joint.physical m
  | some a =>
    rcases a with ⟨y,b⟩
    have q := echoReal x v (show echo x v = some (y,b) from e)
    have even : (profile x (trace x v)).rest = 2*((profile x (trace x v)).rest/2) :=
      lastFree (taps x v) 0 0 43 q.2
    change wire v ∈ (groupedEvent (profile x (trace x v)) y b).paths
    rw [groupedEvent,dif_pos even]
    split
    · rename_i u
      exact groupedMember _ _ _ _ _ even u m q.1
    · exact mem_filter.mpr ⟨mem_univ _,readTerminal _ _ _ q.1⟩
#print axioms markedEvent
end
end Short2755.Primary.Trio.Track
