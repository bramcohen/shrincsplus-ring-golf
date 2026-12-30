import Uniform2752FinalPProductCellCommon
import ShrinkGuardDot2752

/-! Shrink2752.md, guard bank polynomial test. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon
open ShrinkGuard2752 Uniform2754.ChainCompact
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

def bankRows (g : NatBank) (k : ℕ) : List Row :=
  (List.range 5).map (fun t r => g.get (guardIdx k t r))

def weights (q : ℕ) (s : Mix.State) :=
  arrivals s.h s.w (q - s.k - s.x - s.y - s.h - s.w)

theorem bankDot (q : ℕ) (g : NatBank) (s : Mix.State) (r : ℕ) :
    dot (weights q s) (bankRows g s.k) (fun f => f r) = guardNumWith q g s r := by
  simp only [dot, weights, bankRows, List.map_map, Function.comp_def, guardNumWith]

def packedGuardAt (q : ℕ) (sb g : NatBank) (b : PairBank) (i : ℕ) : Bool :=
  let s := getState sb i
  if supportedB q 11 s then
    test (weights q s) (bankRows g s.k) (pairLane (b.get i)) (guardDen q s)
  else true

theorem packed_sound (q : ℕ) (sb g : NatBank) (b : PairBank) (i : ℕ)
    (h : packedGuardAt q sb g b i = true) : checkGuardAt q sb g b i = true := by
  by_cases hs : supportedB q 11 (getState sb i) = true
  · simp only [packedGuardAt, hs, if_true] at h
    simp only [checkGuardAt, hs, if_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro r hr
    rw [← bankDot]
    exact test_le _ _ _ _ h r hr
  · simp only [checkGuardAt, if_neg hs]

def quickGuardAt (q : ℕ) (sb g : NatBank) (b : PairBank) (i : ℕ) :=
  packedGuardAt q sb g b i || checkGuardAt q sb g b i

theorem quickGuardAt_eq (q : ℕ) (sb g : NatBank) (b : PairBank) :
    quickGuardAt q sb g b = checkGuardAt q sb g b := by
  funext i
  cases h : packedGuardAt q sb g b i with
  | false => simp [quickGuardAt, h]
  | true => simp [quickGuardAt, h, packed_sound q sb g b i h]

#print axioms bankDot
#print axioms packed_sound
#print axioms quickGuardAt_eq
end Uniform2754.ChainDetailed.Product.CellCommon
