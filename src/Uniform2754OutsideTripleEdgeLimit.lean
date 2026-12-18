import Uniform2754OutsideTripleEdgeScan
import Uniform2754OutsideTripleEdgeTall
import Uniform2754OutsideTripleEdgeRoute
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Uniform2754.HighSource

theorem limitScan (h m : ℕ) :
    (templates h m).card ≤ scan h (min h (m-1)) m 0 0 :=
  (templateCount h m).trans (by simpa using costScan h (min h (m-1)) m 0 0)

theorem limitCard {h : ℕ} (ht : h=10 ∨ h=11)
    (m : ℕ) (v : m ∈ Icc 7 11) : (templates h m).card ≤ limits m := by
  obtain ⟨a,b⟩ := mem_Icc.mp v
  rcases ht with rfl|rfl
  · interval_cases m
    · exact (limitScan 10 7).trans run7.le
    · exact (limitScan 10 8).trans run8.le
    · exact (limitScan 10 9).trans run9.le
    · exact (limitScan 10 10).trans run10.le
    · exact (limitScan 10 11).trans run11.le
  · interval_cases m
    · exact seven
    · exact eight
    · exact (limitScan 11 9).trans trial.le
    · exact (limitScan 11 10).trans run10'.le
    · exact (limitScan 11 11).trans run11'.le

#print axioms limitCard
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
