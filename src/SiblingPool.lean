import CanonicalRows
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
variable (i : Fin 31)
def borderFee (p : Phys) :=
  if h : Trio.exceptional p then Both.wrapCost i p (atSeam p h) else 0
def combined (f : Bool → ℚ) (g : Phys → ℚ) :=
  let a := max 0 (f true)
  let c := max a (f false)
  let b := Block.roof g
  Cells.weight Windows.G i * (2^48 *
    ((2034/2048)*(a+3/2048*b) + (14/2048)*(c+3/2048*b)))

theorem blendMean (f : Bool → ℚ) (g : Phys → ℚ) (price : Phys → ℚ)
    (outside : ∀ p, Trio.exceptional p → price p ≤ g p)
    (usual : ∀ p, ¬Trio.exceptional p → price p ≤ f (aliasSide p)) :
    Cells.weight Windows.G i * (∑ p, price p) ≤ combined i f g := by
  have k := mixedMean (le_max_left (0:ℚ) (f true))
    (le_max_left (max 0 (f true)) (f false)) (Block.roofZero g) price
    (fun p h => (outside p h).trans (Block.roofAt g p))
    (fun p h u => (usual p h).trans (by rw [show aliasSide p = false by simp [aliasSide,u]]; exact le_max_right _ _))
    (fun p h u => (usual p h).trans (by rw [show aliasSide p = true by simp [aliasSide,u]]; exact le_max_right _ _))
  rw [umean,Trio.card,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by norm_num),mul_comm] at k
  exact mul_le_mul_of_nonneg_left k (Cells.nonneg _ _)

theorem pool (hi : layer i=0) (small : load i ≤ 18) (f : Bool → ℚ)
    (reg : ∀ p, ¬Trio.exceptional p → ordinaryBill i p (aliasSide p) ≤ f (aliasSide p)) :
    TrioCross.amount i (allCoins FullGuard.keep i) ≤ combined i f (borderFee i) := by
  unfold TrioCross.amount allCoins
  simp_rw [umean_sum]
  apply blendMean i f (borderFee i)
  · intro p h
    rw [borderFee,dif_pos h]
    exact (siblingExact i p hi).le.trans (Both.wrapBound i p hi small (atSeam p h))
  · intro p h
    exact (siblingExact i p hi).le.trans ((regularBound i p h).trans (reg p h))
#print axioms pool
end
end Short2755.Primary.Trio.Track.Sibling
