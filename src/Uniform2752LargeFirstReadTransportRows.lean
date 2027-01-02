import Uniform2752LargeFirstReadPaidRows
import Uniform2752RetainedDonor
import Uniform2752InteriorBandBoundedDot

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns.Fanout Retained
namespace Board

/-- The ten selection prices at lag n for a target at date t, block l
and incoming flag f. No lag before date zero can carry a payment. -/
def wireActive (j t l f n : ℕ) : Prop :=
  n ≤ t ∧ t-n ≠ j ∧ included j l f (t-n)

instance wireActiveDec (j t l f n : ℕ) : Decidable (wireActive j t l f n) := by
  unfold wireActive included
  infer_instance

def wireRow (e j : ℕ) (b : Bool) (t l f n : ℕ) : List ℕ :=
  (List.range 10).map fun i =>
    if wireActive j t l f n then Recorded.donor e j b (t-n) i else 0

def wireRows (e j : ℕ) (b : Bool) (t l f : ℕ) : List (List ℕ) :=
  (List.range 11).map fun i => wireRow e j b t l f (9+i)

def wireCost (e j : ℕ) (b : Bool) (t l f : ℕ) (g : Bool) : ℕ :=
  Uniform2752InteriorBandTransport.transport g (wireRows e j b t l f)

theorem wire_at (e j : ℕ) (b : Bool) (t l f i : ℕ) (hi : i < 11) :
    (wireRows e j b t l f).getD i [] = wireRow e j b t l f (9+i) := by
  simp [wireRows,List.getD,List.getElem?_map,List.getElem?_range hi]

theorem wire_full (e j : ℕ) (b : Bool) (t l f : ℕ) : fullRows (wireRows e j b t l f) := by
  intro i hi
  rw [wire_at e j b t l f i hi]
  simp [wireRow]

theorem wire_value (e j : ℕ) (b : Bool) (t l f n : ℕ) (lo : 9 ≤ n) (hi : n < 20)
    (i : Fin 10) :
    pricesAt (wireRows e j b t l f) (2^25) n i =
      if wireActive j t l f n then (Recorded.donor e j b (t-n) i.val : ℚ) / 2^25 else 0 := by
  rw [pricesAt,wire_at e j b t l f (n-9) (by omega),Nat.add_sub_of_le lo,vector,wireRow]
  rw [List.getD,List.getElem?_map,List.getElem?_range i.isLt]
  by_cases ha : wireActive j t l f n <;> norm_num [ha]

#print axioms wire_at
#print axioms wire_full
#print axioms wire_value
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
