import Uniform2754RimArithmeticSieve
import Uniform2754RimArithmeticScale

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

def centerAvoid (g : GuardRank) (mask : ℕ) : ℕ :=
  (guardRanks.map fun q =>
    let r := decide (q.i ≥ g.i)
    q.w * (2 * (passed [false,false,true,true] mask).toNat +
      (passed [decide (q.j ≥ g.j),decide (q.k ≥ g.k),r,r] mask).toNat +
      (passed [true,decide (q.j = 13 ∧ g.k = 0),r,r] mask).toNat)).sum

def centerGuard (c : ℕ) : ℤ :=
  (guardRanks.map fun g => (g.w : ℤ) * (4 * sift (fun mask => (centerAvoid g mask : ℤ)^c))).sum *
    1020^(78-c)

def selections : ℕ → (List Bool → ℤ) → ℤ
  | 0,g => g []
  | n+1,g => 2 * (selections n (fun p => g (false::p)) - selections n (fun p => g (true::p)))

def blank (p : List Bool) : Pattern := p.map (fun s => (s,false,false))

def centerKernel (c i : ℕ) : ℤ := selections 4 fun p => (kernel (blank p) c 0 i : ℤ)

def centerStep (T : ℕ → ℤ) (c : ℕ) : ℤ :=
  ((List.range (c+1)).map fun i => centerKernel c i * T i).sum

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
