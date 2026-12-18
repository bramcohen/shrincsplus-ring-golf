import WordCDF
import WordRank
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000

variable {J : Type} [Fintype J] [DecidableEq J]

theorem common (v : J → Vec) (u : Vec) (b : Signs) :
    test u b (vectorMax v) ↔ test u b 0 ∧ ∀ j, test u b (v j) := by
  constructor
  · intro h
    refine ⟨fun d => lt_of_le_of_lt (Nat.zero_le _) (h d),?_⟩
    intro j d
    exact lt_of_le_of_lt (le_sup (f:=fun i => v i d) (mem_univ j)) (h d)
  · rintro ⟨pos,h⟩ d
    have p := pos d
    change 0 < _ at p
    let n := u d + if b d then 1 else 0
    have z : univ.sup (fun i => v i d) ≤ n-1 := by
      apply Finset.sup_le
      intro j _
      have g : v j d < n := h j d
      omega
    change 0 < n at p
    change univ.sup (fun i => v i d) < n
    omega

variable {A : J → Type} [∀ i, Fintype (A i)] (G : ∀ j, A j → Vec) (P : ∀ j, A j → ℚ)
def merge (a : ∀ j, A j) := vectorMax (fun j => G j (a j))
def measure (a : ∀ j, A j) := ∏ j, P j (a j)
def independent (u : Vec) (b : Signs) :=
  if test u b 0 then ∏ j, cdf (G j) (P j) u b else 0

theorem productCDF : cdf (merge G) (measure P) = independent G P := by
  funext u b
  unfold independent cdf merge measure
  rw [Fintype.prod_sum (fun j a => if test u b (G j a) then P j a else 0)]
  split
  · rename_i z
    apply sum_congr rfl
    intro a _
    rw [allProduct]
    simp only [common,z,true_and]
  · rename_i z
    apply sum_eq_zero
    intro a _
    exact if_neg (fun h => z ((common _ _ _).mp h).1)

theorem weighted (g : Vec → ℚ) :
    (∑ a, measure P a * g (merge G a)) =
      ∑ u ∈ univ.image (merge G), differenceAt (independent G P) u * g u := by
  rw [←productCDF]
  exact integrate _ _ _

theorem shiftCounts (s : Index) (d : ℕ) :
    (∑ a, measure P a * jump (locate (rankRatio s (merge G a))) d) =
      ∑ u ∈ univ.image (merge G), differenceAt (independent G P) u *
        jump (locate (rankRatio s u)) d :=
  weighted G P (fun u => jump (locate (rankRatio s u)) d)

#print axioms productCDF
#print axioms shiftCounts
end
end Short2755.Primary.Trio.Track.Block
