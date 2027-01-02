import Uniform2752LargeFirstReadBoardTripleCap
import Uniform2752InteriorBandAgeSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

def ageArc (g : Fin 3) (x : Fin 33) : Arc := (⟨3+g.val,by omega⟩,x)

def largeArray (w : Path) (j : ℕ) (v : Interval) (g : Fin 3) (x : Fin 33) :=
  if Contacts.Sieve.Large.interior (ageArc g x) then arcEdge w j v (ageArc g x) else 0

def smallArray (w : Path) (j : ℕ) (v : Interval) (x : Marker) :=
  if inside x then firstEdge w j v (6+x.1.val) x.2.val else 0

theorem largeArray_nn (w : Path) (j : ℕ) (v : Interval) (g : Fin 3) (x : Fin 33) :
    0 ≤ largeArray w j v g x := by
  unfold largeArray
  split
  · exact firstEdge_nn _ _ _ _ _
  exact le_rfl

theorem smallArray_nn (w : Path) (j : ℕ) (v : Interval) (x : Marker) :
    0 ≤ smallArray w j v x := by
  unfold smallArray
  split
  · exact firstEdge_nn _ _ _ _ _
  exact le_rfl

theorem largeArray_arc (w : Path) (j : ℕ) (v : Interval) (x : Arc) (hx : Contacts.Sieve.Large.interior x) :
    largeArray w j v (Contacts.Sieve.Large.age x) x.2 = arcEdge w j v x := by
  have eq : ageArc (Contacts.Sieve.Large.age x) x.2 = x := by
    refine Prod.ext ?_ rfl
    exact Fin.ext (Nat.add_sub_of_le hx.1)
  rw [largeArray,eq,if_pos hx]

#print axioms largeArray_arc
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
