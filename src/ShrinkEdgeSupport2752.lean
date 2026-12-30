import Uniform2752FinalPProductCellCommon

/-! Shrink2752.md, Contract metadata from one edge invariant. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainCompact
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem edge_support (q j k x y m role older : Nat) (e : CompactEdge)
    (hj : j ≤ 10)
    (act : activeContractCoreB q (min q 9) j k x y m role older = true)
    (he : e.a + e.b ≤ k + m) :
    supportedB q (j+1) (nextStateKXY k x y m older e) = true := by
  simp only [activeContractCoreB,Bool.and_eq_true,decide_eq_true_eq] at act
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,hkm⟩,ht⟩,_⟩,_⟩,hd⟩ := act
  simp only [supportedB,Bool.and_eq_true,decide_eq_true_eq]
  simp only [nextStateKXY,Mix.count]
  refine ⟨⟨⟨by omega,by omega⟩,by omega⟩,?_⟩
  split
  · omega
  · split
    · simp only [if_pos (show j = 0 by omega),decide_eq_true_eq] at hd
      exact decide_eq_true ⟨hd.2.1, hd.2.2.2.2.2⟩
    · split
      · simp only [if_neg (show j ≠ 0 by omega),if_pos (show j = 1 by omega),
          decide_eq_true_eq] at hd
        exact decide_eq_true hd.1
      · split
        · rfl
        · have hh : 3 ≤ j ∧ j ≤ 9 := by omega
          simp only [if_neg (show j ≠ 0 by omega),if_neg (show j ≠ 1 by omega),
            if_neg (show j ≠ 2 by omega),if_pos hh,decide_eq_true_eq] at hd
          exact decide_eq_true (by omega)

#print axioms edge_support
end Uniform2754.ChainDetailed.Product.CellCommon
