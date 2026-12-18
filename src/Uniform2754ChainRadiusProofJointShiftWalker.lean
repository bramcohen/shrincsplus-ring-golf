import Uniform2754ChainRadiusProofJointShiftPass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
local notation "Term" => Fin 11 → Marked → ℚ


abbrev Walker := (Marked → ℚ) → ℚ
def Adds (W : Walker) := ∀ f g : Marked → ℚ, W (fun s => f s + g s) = W f + W g
def beginWalk (u q : ℕ) : Walker :=
  fun f => rootMix u q (fun j => f ⟨⟨j,0,0,0⟩,0,0,0⟩)
theorem beginAdds (u q : ℕ) : Adds (beginWalk u q) := by
  intro f g
  simp only [beginWalk,rootMix,mul_add,sum_add_distrib,add_div]

def passOn (u q : ℕ) (A : PairCharges) (p : ℕ) (W : Walker) : Walker :=
  let b : Fin 11 := ⟨7-(p+1),by omega⟩
  fun f => W fun s => pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => f (s.step j n t c z))

theorem stepAdd (u q : ℕ) (A : PairCharges) (b : Fin 11) (f g : Marked → ℚ) (s : Marked) :
    pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => f (s.step j n t c z) + g (s.step j n t c z)) =
    pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => f (s.step j n t c z)) +
    pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => g (s.step j n t c z)) := by
  simp only [pairedStep,planned,dualScan,scan]
  iterate 5
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [←mul_add]
    congr 1
  split
  · rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    ring
  simp

theorem passAdds (u q : ℕ) (A : PairCharges) (p : ℕ) {W : Walker} (h : Adds W) :
    Adds (passOn u q A p W) := by
  intro f g
  simp only [passOn,stepAdd]
  exact h _ _

def collect (u q : ℕ) (A : PairCharges) (E : Term) : ℕ → Walker → ℚ
  | 0, W => W (E 7)
  | p+1, W => collect u q A E p (passOn u q A p W) +
      W (E ⟨7-(p+1),by omega⟩)

theorem collectEq (u q : ℕ) (A : PairCharges) (E : Term) (p : ℕ) {W : Walker} (h : Adds W) :
    collect u q A E p W = W (singleCost u q A E p) := by
  induction p generalizing W with
  | zero => rfl
  | succ p ih =>
    rw [collect,ih (passAdds u q A p h)]
    simp only [passOn]
    rw [← h]
    rfl
#print axioms collectEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

