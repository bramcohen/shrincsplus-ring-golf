-- The thinning entry of the load-six fold for e + l = 6 as `mantissa * 2^exp` built factor by factor, every product and sum
-- rounded UP to a 50-bit mantissa (entry ruling, 17 Dec 2026): up50, mulUp, addUp, prodUp, sumUp (with the soundness lemmas),
-- wideFactors / wideTerms / wideBound and the kernel-checked instance wide_entry_le_16_6. The general bound over all widths and
-- kinds is wide_entry_le_all in SixWideEntries.lean. Replayed on the shared machine: all goals proved.
import Uniform2754ChainRadiusProofJointShiftLightSixRun
import Uniform2754ChainRadiusProofJointShiftLightFree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset
namespace Reuse
namespace Later
namespace Six

/-- Round up to a 50-bit mantissa times a power of two (SixCounter's `compress` with 50 mantissa bits). -/
def up50 (n : ℕ) : ℕ :=
  if n < 2 ^ 50 then n else
    let x := n.log2 + 1 - 50
    ((n + 2 ^ x - 1) / 2 ^ x) * 2 ^ x

theorem up50_ge (n : ℕ) : n ≤ up50 n := by
  unfold up50
  split_ifs with h
  · exact le_rfl
  · have hd : 0 < 2 ^ (n.log2 + 1 - 50) := by positivity
    have h1 := Nat.div_add_mod (n + 2 ^ (n.log2 + 1 - 50) - 1) (2 ^ (n.log2 + 1 - 50))
    have h2 := Nat.mod_lt (n + 2 ^ (n.log2 + 1 - 50) - 1) hd
    rw [Nat.mul_comm]
    generalize hA : 2 ^ (n.log2 + 1 - 50) * ((n + 2 ^ (n.log2 + 1 - 50) - 1) / 2 ^ (n.log2 + 1 - 50)) = A at h1 ⊢
    generalize (n + 2 ^ (n.log2 + 1 - 50) - 1) % 2 ^ (n.log2 + 1 - 50) = r at h1 h2
    generalize 2 ^ (n.log2 + 1 - 50) = d at h1 h2 hd
    omega
/-- At most `2^-49` relative loss. -/
-- (the tightness bound up50 n <= n + n / 2^49 + 1 is not needed for soundness and is not stated)

def mulUp (a b : ℕ) : ℕ := up50 (a * b)
def addUp (a b : ℕ) : ℕ := up50 (a + b)
def prodUp (xs : List ℕ) : ℕ := xs.foldl mulUp 1
def sumUp (xs : List ℕ) : ℕ := xs.foldl addUp 0

theorem mulUp_ge (a b : ℕ) : a * b ≤ mulUp a b := up50_ge _
theorem addUp_ge (a b : ℕ) : a + b ≤ addUp a b := up50_ge _
theorem foldMul_ge (xs : List ℕ) : ∀ acc, acc * xs.prod ≤ xs.foldl mulUp acc := by
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.prod_cons]
    calc acc * (x * xs.prod) = (acc * x) * xs.prod := by rw [Nat.mul_assoc]
      _ ≤ mulUp acc x * xs.prod := Nat.mul_le_mul_right _ (mulUp_ge acc x)
      _ ≤ _ := ih _
theorem prodUp_ge (xs : List ℕ) : xs.prod ≤ prodUp xs := by
  have := foldMul_ge xs 1
  simpa [prodUp] using this
theorem foldAdd_ge (xs : List ℕ) : ∀ acc, acc + xs.sum ≤ xs.foldl addUp acc := by
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.sum_cons]
    calc acc + (x + xs.sum) = (acc + x) + xs.sum := by rw [Nat.add_assoc]
      _ ≤ addUp acc x + xs.sum := Nat.add_le_add_right (addUp_ge acc x) _
      _ ≤ _ := ih _
theorem sumUp_ge (xs : List ℕ) : xs.sum ≤ sumUp xs := by
  have := foldAdd_ge xs 0
  simpa [sumUp] using this

def wideZ (kind : ℕ) : ℕ := if kind < 4 then 255 else 1445
/-- number of one bits among the low eight (masks are below 16); structural, so the kernel can evaluate it -/
def popc (n : ℕ) : ℕ := ((List.range 8).filter fun i => n.testBit i).length
/-- `p_n = alpha_n + beta_n R` of SixCounter.wide, as the pair `(alpha_n, beta_n)`. -/
def wideAlpha (kind v n : ℕ) : ℕ := if 4 - kind ≤ n then wideZ kind * (32 + 32 * (1 - v) - 2 ^ (n + 1)) else 0
def wideBeta (kind n : ℕ) : ℕ := if 4 - kind ≤ n then wideZ kind * 2 ^ (n + 1) else 0

/-- Factors of one term: weight, perm factors, the two binomial expansions (choose, beta power, alpha power), and the
four mask factors; `c1`, `c2` are the `R`-degrees taken from the two powers, `dm` the mask-bit subset that takes `R`. -/
def wideFactors (kind e m v c1 c2 dm : ℕ) : List ℕ :=
  let l := 6 - e
  let z := wideZ kind
  let h := 2 * popc (m / 4)
  let t := 2 * popc (m % 4)
  let a2 := wideAlpha kind v 2 + wideAlpha kind v 3
  let b2 := wideBeta kind 2 + wideBeta kind 3
  let a1 := wideAlpha kind v 0 + wideAlpha kind v 1
  let b1 := wideBeta kind 0 + wideBeta kind 1
  [(if m ≠ 0 then 1 else 4) * z * Nat.descFactorial l h * Nat.descFactorial e t,
   Nat.choose (l - h) c1, b2 ^ c1, a2 ^ (l - h - c1), Nat.choose (e - t) c2, b1 ^ c2, a1 ^ (e - t - c2),
   2 ^ (4 - popc m)] ++
  ((List.range 4).filterMap fun n =>
    if m.testBit n then
      some (if dm.testBit n then 128 * z * wideBeta kind n else 128 * z * (16 * z + wideAlpha kind v n))
    else none)

/-- All terms of the entry `s`: masks `m = 2a + i`, `v ∈ {0,1}`, and the degree splits with `c1 + c2 + popc dm = s`. -/
def wideTerms (kind e : ℕ) (i j out : Bool) (s : ℕ) : List ℕ :=
  let l := 6 - e
  (List.range 8).flatMap fun a' =>
    let a := 2 * a'
    let m := a + i.toNat
    let h := 2 * popc (m / 4)
    let t := 2 * popc (m % 4)
    if (j || a ≠ 0 || out) ∧ m % 2 ^ (4 - kind) = 0 ∧ h ≤ l ∧ t ≤ e then
      [0, 1].flatMap fun v =>
        (List.range (l - h + 1)).flatMap fun c1 =>
          (List.range (e - t + 1)).flatMap fun c2 =>
            (List.range (2 ^ 4)).filterMap fun dm =>
              if c1 + c2 + popc dm = s ∧ dm &&& m = dm then some (prodUp (wideFactors kind e m v c1 c2 dm)) else none
    else []

/-- The rounded-up entry. -/
def wideBound (kind e : ℕ) (i j out : Bool) (s : ℕ) : ℕ := sumUp (wideTerms kind e i j out s)

/- The general bound `wide_entry_le_all` (u in 16, 32, 64; b <= 7) is in SixWideEntries.lean, which imports this file and proves it
from the 24 kernel instances. Python check (SixWideBound.py): wideBound >= SixCounter.wide digit at all 1,960 (kind,e,i,j,out,s), and
equal there: all intermediate products have odd part below 2^50, so the rounding loses nothing for e + l = 6. -/

/-- One (u, kind) checked by kernel evaluation: u = 16, b = 6 (kind 4), every (e, i, j, out, s). The other 17 pairs
(u in 16, 32, 64; b in 2..7) are the same statement with the constants changed. -/
theorem wide_entry_le_16_6 : ∀ e : Fin 7, ∀ i j h : Bool, ∀ s : Fin 7,
    upperTotal 16 6 0 e.val (6 - e.val) i j s.val h ≤ wideBound 4 e.val i j h s.val := by
  decide +kernel

#print axioms wide_entry_le_16_6
#print axioms up50_ge
#print axioms prodUp_ge
#print axioms sumUp_ge

end Six
end Later
end Reuse
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
