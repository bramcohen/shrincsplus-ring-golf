import Uniform2754ChainRimSlice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack







def refour (x y z w : ℕ) : Fin 4 → ℕ :=
  fun i => if i.val=0 then x else if i.val=1 then y else if i.val=2 then z else w

theorem refour_eq (t : Fin 4 → ℕ) : refour (t 0) (t 1) (t 2) (t 3) = t := by
  funext i
  fin_cases i <;> rfl

def materialize (u b n : ℕ) (t : Fin 4 → ℕ) :=
  canon (t 0) fun x => canon (t 1) fun y => canon (t 2) fun z => canon (t 3) fun w =>
    quickProfile u b n (refour x y z w)

theorem materialize_eq (u b n : ℕ) (t : Fin 4 → ℕ) :
    materialize u b n t = quickProfile u b n t := by
  simp only [materialize,canon_eq,refour_eq]

def fastRank (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (bins rows size i : ℕ) :=
  if h : i < radix b.val then
    let t := testRank b.val ⟨i,h⟩ x
    let j := extractBin bins i
    decide (j < size) &&
      matchRow (materialize u b.val n t) (asLines rows j)
  else true

theorem fastRankEq (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask) (bins rows size : ℕ) :
    fastRank u b n x bins rows size = oneRank u b n x bins rows size := by
  funext i
  simp only [fastRank,oneRank,catalogueCheck,materialize_eq]

