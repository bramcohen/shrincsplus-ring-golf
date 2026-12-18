import Uniform2754HighSourceRollingSeal
import Uniform2754HighSourceJointCalculation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
local instance : DecidableEq Joint.Entry := Classical.typeDecidableEq Joint.Entry

theorem pricesGood (x : Ledger) : good (prices x) := by
  intro p
  unfold prices seed
  split
  · unfold perRole lift
    positivity
  exact le_rfl

theorem runGood (L : List Step) (x : Ledger) : good (run L (prices x)) := by
  induction L with
  | nil => exact pricesGood x
  | cons S L ih =>
    intro z
    exact sum_nonneg fun p h => mul_nonneg (ih p) (entryNN S h z)

def sectionOf (H k h d : ℕ) := ((range (h+1)) ×ˢ (range (h+1))).filter
  fun z => z.1+z.2≤h ∧ k+h+d≤H

def readAt (T : Table) (k h d : ℕ) (z : ℕ × ℕ) : Joint.Entry :=
  ⟨z.1,z.2,T ⟨k,h-z.1-z.2,z.1,z.2,d⟩⟩

def project (T : Table) (H k : ℕ) : Joint.Stream :=
  fun h d => (sectionOf H k h d).image (readAt T k h d)

theorem projection (T : Table) (H k h d i j : ℕ) :
    Joint.packed (project T H k) h d i j =
      ∑ z ∈ sectionOf H k h d,T ⟨k,h-z.1-z.2,z.1,z.2,d⟩ * Joint.factor z.1 z.2 i j := by
  unfold Joint.packed Joint.grid project
  rw [sum_image]
  · rfl
  intro z _ y _ he
  exact Prod.ext (congrArg Joint.Entry.b he) (congrArg Joint.Entry.c he)

theorem projectFits (L : List Step) (x : Ledger) (H k h d : ℕ) :
    Joint.fits (project (run L (prices x)) H k h d) h := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact ⟨runGood L x _,(mem_filter.mp hz).2.1⟩

theorem projectValid (L : List Step) (x : Ledger) (H k : ℕ) :
    Joint.valid (Joint.packed (project (run L (prices x)) H k)) := by
  intro h d i j
  exact sum_nonneg fun a ha => mul_nonneg ((projectFits L x H k h d a ha).1) (by positivity)
#print axioms projection
#print axioms projectValid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
