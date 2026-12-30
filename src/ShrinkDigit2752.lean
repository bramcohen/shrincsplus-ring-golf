import ShrinkConvolve2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainCompact

theorem digit_bound {q capN j : Nat} {sb : NatBank} {next : PairBank}
    (hcap : capN = min q 9) (hinv : checkRankInv capN sb = true)
    (hwf : checkRange 0 (numStates capN) (checkWellFormedAt q sb j next) = true)
    {s : Mix.State} (hs : supportedB q j s = true) :
    Bounded R144 (next.get (Mix.rank capN s)).2 (next.get (Mix.rank capN s)).1 72 := by
  have hcnt : Mix.count s ≤ capN := hcap ▸ ((supportedB_iff q j s).mp hs).count_le
  obtain ⟨hrlt, hsinv⟩ := rank_state_inv hinv hcnt
  have h := checkRange_zero hwf hrlt
  unfold checkWellFormedAt at h
  dsimp only at h
  rw [hsinv, if_pos hs] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  intro i hi
  have e := h.2 i hi
  rw [fieldAt, Nat.shiftRight_eq_div_pow, Nat.pow_mul] at e
  change (next.get (Mix.rank capN s)).2 / (2^144)^i % 2^144 ≤ _
  rw [e]
  exact readBankLane_le_zero capN next s h.1.2 _ (by split <;> omega)

theorem ready_of_meta {q u capN j : Nat} {sb : NatBank} {eb : EdgeBank} {next : PairBank}
    (hcap : capN = min q 9) (hinv : checkRankInv capN sb = true)
    (hwf : checkRange 0 (numStates capN) (checkWellFormedAt q sb (j+1) next) = true)
    (hm : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN j sb eb) = true)
    {k x y m role older : Nat} (ha : activeContractCoreB q capN j k x y m role older = true) :
    ∀ e ∈ eb.get (groupIdx (shapeOf u j) role k m),
      Ready (successor capN next k x y m older) e := by
  have h := checkContractMeta_at q u capN j sb eb hinv hm k x y m role older ha
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro e he
  exact ⟨digit_bound hcap hinv hwf (h e he).1, (h e he).2⟩

#print axioms digit_bound
#print axioms ready_of_meta
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
