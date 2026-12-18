import Uniform2754ChainBinsLookup
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Uniform2754.ChainMask _root_.Alias29.Transform
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def allBins (d n z : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => allBins d n z j + bin n z j * d^(j+1)

theorem allBinsEq (d n z k : ℕ) :
    allBins d n z k = ∑ j ∈ range k, bin n z j * d^(j+1) := by
  induction k with
  | zero => simp [allBins]
  | succ k ih => rw [allBins,ih,sum_range_succ]

theorem sweepLin (n : ℕ) (f : ℕ → (Fin n → Fin 2) → ℤ) (c : ℕ → ℤ) :
    sweep n (fun s => ∑ j ∈ range 12, f j s * c j) =
      ∑ j ∈ range 12, sweep n (f j) * c j := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep,ih (fun j s => f j (Fin.cons 0 s)),ih (fun j s => f j (Fin.cons 1 s))]
    simp only [sweep,sub_mul,sum_sub_distrib]

theorem fastG (b : ℕ) (g : ℕ → ℕ) (x y z w : ℕ) :
    Paths.quickDiff b g x y z w =
      Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b) g (Paths.tuple4 x y z w) := by
  rw [Paths.quickEq,Uniform2754.ChainMask.weight,diff,diff]
  apply congrArg
  funext s
  split
  · rename_i h
    rw [lookupEq _ _ h]
  rfl

def weightedBins (d b x y z w : ℕ) :=
  Paths.quickDiff b (fun v => allBins d (Paths.radix b) v 12) x y z w

def byTime (b x y z w : ℕ) := weightedBins (2^264) b x y z w
def allTimes (b x y z w : ℕ) := weightedBins 1 b x y z w

theorem weightedBinsEq (d b x y z w : ℕ) :
    weightedBins d b x y z w =
      ∑ j ∈ range 12, Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b)
        (fun v => bin (Paths.radix b) v j) (Paths.tuple4 x y z w) * (d:ℤ)^(j+1) := by
  rw [weightedBins,fastG]
  unfold Uniform2754.ChainMask.weight diff
  rw [←sweepLin]
  apply congrArg
  funext s
  split <;> simp [*,allBinsEq]

theorem byTimeEq (b x y z w : ℕ) :
    byTime b x y z w =
      ∑ j ∈ range 12, Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b)
        (fun v => bin (Paths.radix b) v j) (Paths.tuple4 x y z w) * (2^264:ℤ)^(j+1) := by
  rw [byTime,weightedBinsEq]
  push_cast
  rfl

theorem allTimesEq (b x y z w : ℕ) :
    allTimes b x y z w =
      ∑ j ∈ range 12, Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b)
        (fun v => bin (Paths.radix b) v j) (Paths.tuple4 x y z w) := by
  simp [allTimes,weightedBinsEq]

#print axioms byTimeEq
#print axioms allTimesEq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
