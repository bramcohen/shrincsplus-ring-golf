import Uniform2752InteriorJointRecordEncoder
import Uniform2752InteriorJointWordCover
import Uniform2752InteriorJointIntervalMean
import Uniform2752InteriorJointRankProduct

/-! JointFibreIntervals2752. Per-label `[0, 45)` `Intervals.sep` factorization,
`ownerCancel`, and 11-block `rankProduct` factorization for `6.2.2.10`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch Law Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

variable {k : Fin 3} {q : ℕ}

/-- Interval-and-rank domination package for a single draw `g : Draw q` on a fixed
initial center set `I` and target core `R`, using pairwise-disjoint bit intervals
`D : Intervals J (Fin q) 45` and block-separated rank tests `test`. -/
structure FibreIntervalSpec (k : Fin 3) (q : ℕ) (I : Finset (Fin q)) (g : Draw q) where
  R : Core k
  J : Type
  [finJ : Fintype J]
  D : Intervals J (Fin q) 45
  W : ∀ i, Fin (Event.width k) → Bits (D.len i) → Prop
  a : ℚ
  T : Fin 11 → Type
  [finT : ∀ i, Fintype (T i)]
  label : Outside k q → ∀ i, T i → Fin q
  inj : ∀ o i, Function.Injective (label o i)
  test : ∀ i, Digit i → (T i → Digit i) → ℚ
  nn : ∀ i t v, 0 ≤ test i t v
  off : ∀ a' r, centersAt k a' r 0 ≠ I → g a' r = 0
  vectors : ∀ o x r, Function.uncurry g ((splitAll k q).symm (o, x, r)) ≤
    (∏ i, test i (r i) (fun u => x (label o i u) i)) * wordRest I R D W a o

attribute [instance] FibreIntervalSpec.finJ FibreIntervalSpec.finT

/-- Apply `wordMean` (`wordCover` + `intervalMean` + `ownerCancel`) to a `FibreIntervalSpec`. -/
theorem fibreIntervalBound {I : Finset (Fin q)} {g : Draw q}
    (S : FibreIntervalSpec k q I g) :
    startMean k I g ≤
      wordConstant I S.R S.D S.W S.a / ((16 * 2 ^ k.val : ℚ) * 2 ^ 44) *
        (∏ l, firstFactor I S.R (wordFactor S.D S.W) l) *
        ∏ i, avg (fun v : S.T i → Digit i => avg (fun t => S.test i t v)) :=
  wordMean I S.R S.D S.W g S.off S.a S.label S.inj S.test S.nn S.vectors

/-- 11-block shared-target rank factorization wrapper around `Sites.rankProduct`. -/
theorem fibreRankFactor (a : Bucket q) (r : Ticket)
    (xs : ∀ b : Fin 11, List (BlockNames k a r (4 * b.val)))
    (nd : ∀ b, (xs b).Nodup) (full : ∀ b u, u ∈ xs b)
    (F : Fin 11 → Uniform2752InteriorBandCore.Exact.Atom → ℚ) :
    avg (fun v : Fin q → Vector11 => avg (fun w : Vector11 =>
      ∏ b : Fin 11, dayMass k a r b *
        F b (blockAtom k (fun i => rerank k (a i) (v i)) (rerank k r w) b))) =
      ∏ b : Fin 11, avg (fun y : BlockNames k a r (4 * b.val) → Digit b =>
        avg (fun t => vectorTest k a r b (xs b) (F b) t y)) :=
  Sites.rankProduct k a r xs nd full F

/-- Combine `fibreIntervalBound` with an algebraic upper bound into the exact
`common * (∏ s ∈ I_roots, M.κ s ...) * (∏ y ∈ present, p x y)` shape expected by `meanPaid`. -/
theorem fibreProductBound {I : Finset (Fin q)} {g : Draw q}
    (S : FibreIntervalSpec k q I g) (bound : ℚ)
    (dom : wordConstant I S.R S.D S.W S.a / ((16 * 2 ^ k.val : ℚ) * 2 ^ 44) *
      (∏ l, firstFactor I S.R (wordFactor S.D S.W) l) *
      (∏ i, avg (fun v : S.T i → Digit i => avg (fun t => S.test i t v))) ≤ bound) :
    startMean k I g ≤ bound :=
  (fibreIntervalBound S).trans dom

#print axioms fibreIntervalBound
#print axioms fibreRankFactor
#print axioms fibreProductBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
