import SeamClasses
namespace Short2755.Primary.Trio.Track.Price
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

def classPrice (Q H A : ℚ) (k : ℕ × Fin 2 × Fin 2) : ℚ :=
  if k.1=1024 then H else if hot k.1 k.2.1 k.2.2 then Q else A

def keys : Finset (ℕ × Fin 2 × Fin 2) := {0,2048,1024} ×ˢ univ

theorem sumPrice (Q H A : ℚ) :
    ∑ k ∈ keys, classPrice Q H A k = 2*Q + 4*H + 6*A := by
  rw [keys,sum_product]
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,classPrice,hot]
  ring

theorem mix (Q H A : ℚ) (q : 0 ≤ Q) (h : 0 ≤ H) (a : 0 ≤ A) (f : Phys → ℚ)
    (c : ∀ x, Trio.exceptional x → f x ≤ classPrice Q H A (classKey x)) :
    umean Phys (fun x => if Trio.exceptional x then f x else 0) ≤
      (2*Q + 4*H + 6*A)/8192 := by
  let g (k : ℕ × Fin 2 × Fin 2) (x : Phys) :=
    (if classKey x = k then (1:ℚ) else 0)*classPrice Q H A k
  have nn (k : ℕ × Fin 2 × Fin 2) : 0 ≤ classPrice Q H A k := by
    unfold classPrice
    split_ifs <;> assumption
  apply le_trans (b := umean Phys (fun x => ∑ k ∈ keys, g k x))
  · apply umean_mono
    intro x
    have gn (k : ℕ × Fin 2 × Fin 2) (_ : k ∈ keys) : 0 ≤ g k x :=
      mul_nonneg (by split <;> norm_num) (nn k)
    split
    · rename_i z
      have t : classKey x ∈ keys := by
        simp only [keys,mem_product,mem_insert,mem_singleton,mem_univ,and_true]
        exact targets x z
      apply le_trans _ (single_le_sum gn t)
      simpa [g] using c x z
    · exact sum_nonneg gn
  rw [umean_sum,←sumPrice,sum_div]
  apply sum_le_sum
  intro k _
  unfold g
  rw [umean_mul_right]
  apply (mul_le_mul_of_nonneg_right (capClass k) (nn k)).trans
  exact le_of_eq (by ring)

theorem feeding (x : Phys) (v : Path) :
    Block.feeds (Block.sigAt x v 41) ↔ parent v=parent (liftPath x) := by
  rw [Block.atFeeds _ _ _ (by decide),Block.sameParent,Fin.ext_iff]
  rfl

#print axioms mix
#print axioms feeding
end
end Short2755.Primary.Trio.Track.Price
