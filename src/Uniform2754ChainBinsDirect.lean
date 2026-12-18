import Uniform2754ChainBinsBundle
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainActive Uniform2754.ChainMask
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 50000

def axis (h a e i z : ℕ) := if a ≤ i ∧ i < e then z else h
def gate (h x y z w v : ℕ) :=
  if v=0 then x else if v=1 then y else if v=2 then z else if v=3 then w else h
def straight (b x y z w a e v : ℕ) :=
  let h := Paths.cap b+1
  if h ≤ gate h x y z w v
  then Paths.cnt b (axis h a e 0 x) (axis h a e 1 y) (axis h a e 2 z) (axis h a e 3 w) else 0

theorem quickStraight (b x y z w : ℕ) (r : Run) :
    quick b r (Paths.tuple4 x y z w) = straight b x y z w (r.atom 2).lo (r.atom 2).hi (r.atom 2).visit := by
  have h : Paths.visits b (r.atom 2) (Paths.tuple4 x y z w) ↔
      ((r.atom 2).visit = 0 → Paths.cap b + 1 ≤ x) ∧
      ((r.atom 2).visit = 1 → Paths.cap b + 1 ≤ y) ∧
      ((r.atom 2).visit = 2 → Paths.cap b + 1 ≤ z) ∧
      ((r.atom 2).visit = 3 → Paths.cap b + 1 ≤ w) := by
    rw [Paths.visits]
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    rfl
  unfold quick straight
  dsimp only
  have v : Paths.visits b (r.atom 2) (Paths.tuple4 x y z w) ↔ Paths.cap b + 1 ≤ gate (Paths.cap b+1) x y z w (r.atom 2).visit := by
    rw [h]; unfold gate; split_ifs <;> omega
  rw [if_congr v rfl rfl]
  rfl

def direct (u b x y z w : ℕ) (c : Kind) :=
  ((choices u b c).map fun q =>
    let a := q.run.atom 2
    straight b x y z w a.lo a.hi a.visit * factors c q (bundleCount c)).sum

theorem directEq (u b x y z w : ℕ) (c : Kind) :
    direct u b x y z w c = bundled u b (Paths.tuple4 x y z w) c := by
  simp only [bundled,quickStraight,direct]

#print axioms directEq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
