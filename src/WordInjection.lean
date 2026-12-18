import BlockFactor
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

variable (i : Fin 31) (x : Phys) (seven : Bool) (t : Fin 14) (d : ℕ)
def effect (u : Vec) := jump (locate (rankRatio (slotAt t) u)) d

def sampleMass (a : Item i x) := ∏ j, chunkPrice x (paths i x a j) seven t / 255

theorem localExpansion (a : Item i x) (z : Shifts 14) :
    localWeight x seven i a z t = ∑ w : Column i, sampleMass i x seven t a *
      effect t (z t) (actualMax i x (paths i x a) (slotAt t) w) := by
  rw [localWeight,physicalFactor,shiftExact]
  simp only [sampleMass,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,umean,
    Column,Fintype.card_fun,Word,Nat.cast_pow,Nat.cast_ofNat,effect,Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

variable {J : Type} [Fintype J] [DecidableEq J] {A : J → Type} [∀ j,Fintype (A j)]
variable (G : ∀ j, A j → Vec) (P : ∀ j, A j → ℚ) (F : ∀ j, A j → Prop)
def rankKernel (k : ℕ) :=
    ∑ u ∈ univ.image (merge G), differenceAt (threshold G P F k) u * effect t d u

theorem rankMeasure (k : ℕ) :
    rankKernel t d G P F k = ∑ y, outcome P F k y * effect t d (merge G y) :=
  (jointOutput G P F k (effect t d)).symm

theorem measureNN (p : ∀ j a, 0 ≤ P j a) (k : ℕ) (y : ∀ j, A j) :
    0 ≤ outcome P F k y * effect t d (merge G y) := by
  apply mul_nonneg _ (jumpNN _ _)
  unfold outcome
  split
  · exact prod_nonneg (fun j _ => p _ _)
  · exact le_rfl

theorem rankPositive (p : ∀ j a, 0 ≤ P j a) (k : ℕ) :
    0 ≤ rankKernel t d G P F k := by
  rw [rankMeasure]
  exact sum_nonneg (fun y _ => measureNN _ _ _ _ _ p _ y)

#print axioms localExpansion
#print axioms rankPositive
end
end Short2755.Primary.Trio.Track.Block
