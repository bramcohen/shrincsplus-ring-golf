import SiblingSeries
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lastBit roll token priceOne echo
variable (i : Fin 31) (x : Phys) (B : Helpers i)
theorem involved (hi : layer i = 0) : contacts i x B ⊆ Block.U x B 13 := by
  rw [alignedSet i x hi]
  intro j hj
  have t : lowPos (B j)%256 = wanted x%256 := (mem_filter.mp hj).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_cases e : exactEnd x (B j)
  · left
    refine ⟨42,?_,?_⟩
    · unfold rangeAt
      rw [(schedule 13 (by decide)).1,(schedule 13 (by decide)).2.1]
      decide
    · rw [exactEnd,wanted,preChild,preChild,preSibling] at e
      exact .inr (e.imp_right Or.inl)
  · right
    refine ⟨rfl,?_⟩
    rw [echo,if_neg e,if_pos t]
    simp

def pairedLane : Lane := fun s =>
  {lane x B s with output := if s.val = 13 then (contacts i x B).card else (lane x B s).output}

theorem legalPair (hi : layer i = 0) {seven : Bool} (ht : ordinaryTarget x seven) :
    legal (load i) (pairedLane i x B) := by
  obtain ⟨a,b,c⟩ := laneLegal x B ht
  refine ⟨a,?_,?_⟩
  · intro t
    obtain ⟨h,u,v⟩ := b t
    refine ⟨h,?_,v⟩
    change (if t.val = 13 then (contacts i x B).card else (lane x B t).output) ≤
      (K x B t.val).card + (Block.R x B t.val).card
    split
    next e =>
      rw [e,←triggers x B 13 (by decide)]
      exact card_le_card (involved i x B hi)
    · exact u
  · intro t
    have e : t.castSucc.val ≠ 13 := by simp; omega
    change (lane x B t.succ).input = _
    rw [c t]
    simp only [Step.after,pairedLane,if_neg e]

#print axioms legalPair
end
end Short2755.Primary.Trio.Track.Sibling
