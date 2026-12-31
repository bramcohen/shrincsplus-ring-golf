import WordSeries
import WordCDF
import WordGate
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset endOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local irreducible] edge lowPos other Rank.endpoint pos Rank.digit grant requirement vectorMax
variable (x : Phys) (v : Path)
def seenAt (n : ℕ) := n<43 ∧ touch (edge v n) (edge (liftPath x) n)
def memory : ℕ → Option ℕ
 | 0 => none
 | n+1 => if seenAt x v n then some n else memory n
def edgePrice (n : ℕ) :=
 if seenAt x v n then localCost v (liftPath x) (memory x v n) n * boost v (liftPath x) n else 1
def chunk (t : ℕ) := ∏ j ∈ range (width 16 t), edgePrice x v (offset t+j)
variable (seven : Bool)
def finalFactor : ℚ := if exactEnd x v then 1/2 else if echo x v=none then 1 else
 aliases seven * aliasUnit seven (restAge x v)/1024
def chunkPrice (t : ℕ) := chunk x v t * if t=13 then finalFactor x v seven else 1
variable (i : Fin 31) (a : Item i x) (d : Shifts 14)
def pathStart := originSet x (paths i x a)
end
end Short2755.Primary.Trio.Track.Block
