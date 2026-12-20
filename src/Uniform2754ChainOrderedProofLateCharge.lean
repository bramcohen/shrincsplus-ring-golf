import Uniform2754ChainOrderedProofCondition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

/-- Every summand in a fixed class carries the same falling factorial. -/
theorem late_length {h c r : ℕ} {l b : ℤ} (hg : g ∈ routes h c r l b) :
    g.length = r := by
  induction r generalizing l b g with
  | zero =>
    rw [routes] at hg
    split at hg
    · exact congrArg List.length (List.mem_singleton.mp hg)
    · simp at hg
  | succ r ih =>
    rw [routes,List.mem_flatMap] at hg
    obtain ⟨i,_,hi⟩ := hg
    split at hi
    · obtain ⟨g',h',rfl⟩ := List.mem_map.mp hi
      exact congrArg Nat.succ (ih h')
    · simp at hi

def classCharge (n r : ℕ) : ℚ := n.descFactorial r * (1/2048:ℚ)^r

theorem common_charge {r : ℕ} (hg : g ∈ templates 11 r) :
    charge n g = classCharge n r := by
  have h : g.length = r := late_length (List.mem_toFinset.mp hg)
  rw [charge,classCharge,h]

theorem charge_sum (n r : ℕ) (price : List Tile → ℚ) :
    ∑ g ∈ templates 11 r, charge n g * price g =
      classCharge n r * ∑ g ∈ templates 11 r, price g := by
  rw [mul_sum]
  exact sum_congr rfl fun g hg => congrArg (· * price g) (common_charge hg)

#print axioms charge_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
