import Windows
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
attribute [local irreducible] edge Joint.read wire

theorem seamShort (x y L : ℕ) (h : L≤128) (hy : y=0 ∨ y=1 ∨ y=2047 ∨ y=2048) :
    (area x L y).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have a : i < L := mem_range.mp (mem_filter.mp hi).1
  have b : j < L := mem_range.mp (mem_filter.mp hj).1
  have u : aligned y ((x+i)%2049) := (mem_filter.mp hi).2
  have v : aligned y ((x+j)%2049) := (mem_filter.mp hj).2
  unfold aligned at u v
  by_cases eq : (x+i)/2049 = (x+j)/2049
  · omega
  rcases hy with rfl|rfl|rfl|rfl <;> omega

theorem fullLong (x L y : ℕ) : (area x L y).card ≤ (L+2048)/2049 * 9 := by
  have h : (area x L y).card ≤ ((range ((L+2048)/2049)) ×ˢ (range 9)).card := by
    apply card_le_card_of_injOn (fun i => (i/2049, ((x+i)%2049)/256))
    · intro i hi
      simp only [mem_coe,area,mem_filter,mem_range,mem_product] at hi ⊢
      omega
    · intro i hi j hj e
      have u : i/2049 = j/2049 ∧ ((x+i)%2049)/256=((x+j)%2049)/256 := Prod.mk.inj e
      have p := (mem_filter.mp hi).2
      have q := (mem_filter.mp hj).2
      unfold aligned at p q
      omega
  rwa [card_product,card_range,card_range] at h

def alignedBit (x : Phys) (b : ℕ) (v : Path) :=
  lowPos v%256=wanted x%256 ∧ lastBit v=b

theorem shiftedClass (x : Phys) (b : ℕ) (v : Path) (h : alignedBit x b v) :
    Joint.terminal v (wanted x+2304) b := by
  have a : lowPos v < 2049 := by
    rw [←(Prod.mk.inj (rawEnd v)).1]
    exact ((edge v 43).1).isLt
  refine ⟨?_,h.2⟩
  change aligned (wanted x+2304) (lowPos v)
  have u := h.1
  unfold aligned
  omega

theorem exactExcluded (x : Phys) (b : ℕ) (v : Path) (n j : ℕ)
    (h : n+1+j=43) (h8 : j≤8) (c : touch (edge v n) (edge (liftPath x) n))
    (d : child (edge v n) ≠ child (edge (liftPath x) n)) (o : alignedBit x b v) :
    Joint.terminal v (wanted x) b := by
  refine ⟨⟨o.1,?_⟩,o.2⟩
  have q := afterDeparture v (liftPath x) n j (by omega) h8 c d
  rw [h] at q
  intro e
  apply q
  left
  apply Fin.ext
  rw [(Prod.mk.inj (rawEnd v)).1,(Prod.mk.inj (rawEnd (liftPath x))).1]
  exact e

theorem suffixCost (x y j : ℕ) (hj : j<44) :
    ((area x (2^j) y).card:ℚ)/(2*2^j) ≤ 1/2 ∧
    (8≤j → ((area x (2^j) y).card:ℚ)/(2*2^j) ≤ 1/256) := by
  constructor
  · have h : (area x (2^j) y).card ≤ 2^j :=
      (card_le_card (filter_subset _ _)).trans (le_of_eq (card_range _))
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans ?_
    push_cast
    exact le_of_eq (by field_simp)
  · intro h
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (short _ _ _)) (by positivity)).trans
    exact (by decide +kernel : ∀ k < 44, 8≤k →
      (((2^k+255)/256*2:ℕ):ℚ)/(2*2^k) ≤ 1/256) j hj h
#print axioms seamShort
#print axioms suffixCost
#print axioms exactExcluded
end
end Short2755.Primary.Trio.Track
