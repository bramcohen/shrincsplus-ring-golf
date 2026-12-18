import Uniform2754ChainBinsShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Uniform2754.Small.Digits
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option exponentiation.threshold 50000

def natLane (n : ℕ) (on : Bool) (a : ℕ) : ℕ :=
  (if on then a / 2^48 else 0) + a % 2^24 * 2^3432 +
    a / 2^24 % 2^24 * 2^(3432*(n+1))

theorem natLaneEq (n : ℕ) (on : Bool) (a : ℕ) : (natLane n on a:ℤ) = decode n on a := by
  unfold natLane decode
  rw [pow_mul,show (2^3432:ℕ) = Uniform2754.Small.Digits.cell by decide +kernel]
  cases on <;> simp

def natPair (n k t m center free : ℕ) (on : Bool) :=
  natLane n on (field72 center (m/2)) ^ k * natLane n on (field72 free (m/2)) ^ t

def sparseProduct (n k t l r m center free : ℕ) (on : Bool) : ℤ :=
  let a := field72 center (m/2)
  if 0 < k ∧ (if on then a else a%2^48) = 0 then 0 else
  ((natPair n k t m center free on *
    (if l=0 then 1 else natLane n on (field72 free (8*slotRole r+m/2)) ^ l) : ℕ):ℤ)

theorem sparseProductEq (n k t l r m center free : ℕ) (on : Bool) :
    sparseProduct n k t l r m center free on =
      product9 n on (read9 center free r m) k t l := by
  rw [←sharedProductEq]
  simp only [sparseProduct,sharedProduct,natPair,commonPair,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ite,Nat.cast_one,natLaneEq]

def sparseCore (k t l r : ℕ) (total timed : ℤ) (center free : ℕ) : ℤ :=
  let n := k+(t+l)
  (if total=0 then 0 else total * sparseProduct n k t l r 0 center free true) +
  (if 0 < k then
    if timed = 0 then 0 else
      timed * signed8 (fun m => sparseProduct n k t l r m center free true -
        sparseProduct n k t l r m center free false)
   else 0)

theorem sparseEq (k t l r : ℕ) (total timed : ℤ) (center free : ℕ) :
    sparseCore k t l r total timed center free = core k t l r total timed center free := by
  simp only [sparseCore,core,sparseProductEq]

def sparseFused (u b k t l r x y z w : ℕ) :=
  sparseCore k t l r (allTimes b x y z w) (byTime b x y z w)
    (rolled u b x y z w .center) (rolled u b x y z w .free)

theorem sparseFusedEq (u b k t l r : ℕ) (hr : usedRole r) :
    Uniform2754.Small.Digits.result u b k t l r = scan b (sparseFused u b k t l r) := by
  rw [fusedEq _ _ _ _ _ _ hr]
  have e : sparseFused u b k t l r = fused u b k t l r := by
    funext x y z w
    exact sparseEq ..
  rw [e]

#print axioms sparseFusedEq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
