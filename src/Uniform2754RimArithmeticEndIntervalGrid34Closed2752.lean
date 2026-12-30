import Uniform2754RimArithmeticEndIntervalBridge
import Uniform2754RimArithmeticFusionEarly34DataClosed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34
set_option maxRecDepth 30000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 4096
-- See ClosedEarlyShelfCost2752.md.
private theorem readPage {α : Type} (f : ℕ → α) (a : α) {j : ℕ} (hj : j ≤ n) :
    f j = (ShrinkDepot2752.shelfPage n f)[j]?.getD a := by
  have h : j < (ShrinkDepot2752.shelfPage n f).length := by
    rw [ShrinkDepot2752.shelfPage,List.length_map,List.length_range]
    exact Nat.lt_succ_of_le hj
  rw [List.getElem?_eq_getElem h,Option.getD_some]
  simp only [ShrinkDepot2752.shelfPage,List.getElem_map,List.getElem_range]

private theorem reversePage (a b j : ℕ) : pageSource (a,b) j = pageSource (b,a) j := by
  simp only [pageSource,shelf,Cap.project,Cap.lookup,min_comm a b,max_comm a b]

theorem grid_shelf : ∀ z ∈ rows, ∀ j ≤ n,
    shelf n w (Cap.lookup 3 n grid) z.1 j = pages z.1 j := by
  intro z hz j hj
  have keys : rows.map Prod.fst = [(0,0),(0,1),(0,3),(1,0),(3,0)] := rfl
  have key : z.1 ∈ rows.map Prod.fst := List.mem_map_of_mem hz
  rw [keys] at key
  simp only [List.mem_cons,List.not_mem_nil,or_false] at key
  change pageSource z.1 j = pages z.1 j
  rcases key with e|e|e|e|e <;> rw [e]
  · exact readPage (pageSource (0,0)) (0,0) hj
  · exact readPage (pageSource (0,1)) (0,0) hj
  · exact readPage (pageSource (0,3)) (0,0) hj
  · exact (reversePage 1 0 j).trans (readPage (pageSource (0,1)) (0,0) hj)
  · exact (reversePage 3 0 j).trans (readPage (pageSource (0,3)) (0,0) hj)

#print axioms readPage
#print axioms reversePage
#print axioms grid_shelf
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34
