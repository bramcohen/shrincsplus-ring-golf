import Uniform2752FinalPGuardFeeConv
import Uniform2752FinalPProductCellCommon

/-!
# The guard convolution as the generator's integer arithmetic (obligations item 6)

`CellCommon.arrivals h w free` folds a five-entry count vector over the arrival rates
(`h` copies of 1920, `w` of 480, `free` of 240, all over `79872`), and `guardNumWith` /
`guardDen` pair it with a bank of cell fees. This module shows that these integers compute
`Saturate.run`, the convolution that `feeConvRun` bounds the guard fee by.

* `foldRun`: for any list of rates `ps` with every `p ≤ 79872` and any start vector,
  `Σ_t (fold ps r)_t · f t = 79872^|ps| · Σ_t r_t · run f (ps / 79872) t`.
* `arrivalsRun`: `Σ_{t<5} (arrivals h w free)_t · f t / 79872^(h+w+free)
  = run f (rates h w free / 79872) 0`.
* `guardNumRun`: when `s.w ≤ n`, `guardNumWith q gBank s r / guardDen q s` is `run` of the bank
  values over `2^204`.
* `runPerm`: `run f l i` depends on `l` only up to permutation.
* `feeConvArrivals`: if the side arrival probabilities `p`, as a multiset, are the rates over
  `79872`, then the guard fee is at most
  `Σ_{t<5} (arrivals h w free)_t · cellGuardFee (card K) t θ / 79872^(h+w+free)`.

Hypotheses, satisfiable together: `p ≤ 79872` holds for the three rates, `s.w ≤ n` is the
generator's state invariant, and for `feeConvArrivals` take `H` of card `h+w+free` and `p` read
off any listing of the rates.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts

/-- The step of `CellCommon.arrivals`, verbatim. -/
def arrStep : List ℕ → ℕ → List ℕ := fun row p =>
  match row with
  | [r0, r1, r2, r3, r4] =>
      let q0 := 79872 - p
      [q0 * r0, p * r0 + q0 * r1, p * r1 + q0 * r2, p * r2 + q0 * r3, p * r3 + 79872 * r4]
  | _ => row

def rates (h w free : ℕ) : List ℕ :=
  List.replicate h 1920 ++ List.replicate w 480 ++ List.replicate free 240

theorem arrivalsFold (h w free : ℕ) :
    Uniform2754.ChainDetailed.Product.CellCommon.arrivals h w free =
      (rates h w free).foldl arrStep [1, 0, 0, 0, 0] := rfl

/-- Rates over `79872`. -/
def probs (ps : List ℕ) : List ℚ := ps.map (fun p : ℕ => ((p : ℕ) : ℚ) / 79872)

theorem probs_cons (p : ℕ) (l : List ℕ) : probs (p :: l) = ((p : ℚ) / 79872) :: probs l := rfl

def dot5 (r : List ℕ) (g : ℕ → ℚ) : ℚ := ∑ t ∈ range 5, (r.getD t 0 : ℚ) * g t

theorem foldRun (f : ℕ → ℚ) (ps : List ℕ) (hps : ∀ p ∈ ps, p ≤ 79872)
    (r0 r1 r2 r3 r4 : ℕ) :
    dot5 (ps.foldl arrStep [r0, r1, r2, r3, r4]) f =
      (79872 : ℚ) ^ ps.length *
        dot5 [r0, r1, r2, r3, r4] (Saturate.run f (probs ps)) := by
  induction ps generalizing r0 r1 r2 r3 r4 with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, pow_zero, one_mul]
    show _ = dot5 _ (Saturate.run f [])
    unfold dot5 Saturate.run
    simp [sum_range_succ]
  | cons p l ih =>
    have hp : p ≤ 79872 := hps p (by simp)
    have hl : ∀ q ∈ l, q ≤ 79872 := fun q hq => hps q (by simp [hq])
    rw [List.foldl_cons]
    change dot5 (l.foldl arrStep [(79872 - p) * r0, p * r0 + (79872 - p) * r1,
      p * r1 + (79872 - p) * r2, p * r2 + (79872 - p) * r3, p * r3 + 79872 * r4]) f = _
    rw [ih hl, List.length_cons, probs_cons]
    unfold dot5
    simp only [sum_range_succ, sum_range_zero, Saturate.run, List.getD_cons_succ,
      List.getD_cons_zero, zero_add]
    norm_num
    push_cast [Nat.cast_sub hp]
    ring

theorem rates_le (h w free : ℕ) : ∀ p ∈ rates h w free, p ≤ 79872 := by
  intro p hp
  simp only [rates, List.mem_append, List.mem_replicate] at hp
  omega

theorem rates_length (h w free : ℕ) : (rates h w free).length = h + w + free := by
  simp [rates]
  omega

theorem arrivalsRun (f : ℕ → ℚ) (h w free : ℕ) :
    dot5 (Uniform2754.ChainDetailed.Product.CellCommon.arrivals h w free) f /
        (79872 : ℚ) ^ (h + w + free) =
      Saturate.run f (probs (rates h w free)) 0 := by
  rw [arrivalsFold, foldRun f _ (rates_le h w free), rates_length]
  have hD : (79872 : ℚ) ^ (h + w + free) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_cancel_left₀ _ hD]
  unfold dot5
  simp [sum_range_succ]

theorem zipSum5 (r : List ℕ) (hr : r.length = 5) (g : ℕ → ℕ) :
    (((List.zipWith (· * ·) r ((List.range 5).map g)).sum : ℕ) : ℚ) =
      dot5 r (fun t => (g t : ℚ)) := by
  match r, hr with
  | [a, b, c, d, e], _ =>
    unfold dot5
    simp [sum_range_succ, List.range_succ]
    ring

theorem arrStep_length (row : List ℕ) (p : ℕ) (h : row.length = 5) :
    (arrStep row p).length = 5 := by
  match row, h with
  | [a, b, c, d, e], _ => rfl

theorem fold_length (ps : List ℕ) (row : List ℕ) (h : row.length = 5) :
    (ps.foldl arrStep row).length = 5 := by
  induction ps generalizing row with
  | nil => exact h
  | cons p l ih => exact ih _ (arrStep_length row p h)

open Uniform2754.ChainDetailed.Product.CellCommon in
theorem guardNumRun (q : ℕ) (gBank : NatBank) (s : Uniform2754.ChainCompact.Mix.State) (r : ℕ)
    (hw : s.w ≤ q - s.k - s.x - s.y - s.h) :
    (guardNumWith q gBank s r : ℚ) / guardDen q s =
      Saturate.run (fun t => (gBank.get (guardIdx s.k t r) : ℚ) / 2 ^ 204)
        (probs (rates s.h s.w (q - s.k - s.x - s.y - s.h - s.w))) 0 := by
  set n := q - s.k - s.x - s.y - s.h with hn
  show (((List.zipWith (· * ·) (arrivals s.h s.w (n - s.w))
      ((List.range 5).map fun t => gBank.get (guardIdx s.k t r))).sum : ℕ) : ℚ) /
      ((1 <<< 204 * 79872 ^ (n + s.h) : ℕ) : ℚ) = _
  have len : (arrivals s.h s.w (n - s.w)).length = 5 := by
    rw [arrivalsFold]; exact fold_length _ _ rfl
  rw [zipSum5 _ len, ← arrivalsRun]
  have e : s.h + s.w + (n - s.w) = n + s.h := by omega
  rw [e]
  unfold dot5
  rw [Nat.shiftLeft_eq, one_mul]
  push_cast
  rw [sum_div, sum_div]
  refine sum_congr rfl fun t _ => ?_
  field_simp
  norm_num

theorem runSwap (f : ℕ → ℚ) (a b : ℚ) (l : List ℚ) (i : ℕ) :
    Saturate.run f (a :: b :: l) i = Saturate.run f (b :: a :: l) i := by
  simp only [Saturate.run]
  ring

theorem runPerm (f : ℕ → ℚ) {l l' : List ℚ} (e : l.Perm l') (i : ℕ) :
    Saturate.run f l i = Saturate.run f l' i := by
  induction e generalizing i with
  | nil => rfl
  | cons x _ ih => simp only [Saturate.run, ih]
  | swap x y l => exact runSwap f y x l i
  | trans _ _ ih1 ih2 => exact (ih1 i).trans (ih2 i)

section Close
variable {K H : Type} [Fintype K] [Fintype H] [DecidableEq K] [DecidableEq H]

/-- The guard fee at any target site, as the generator's integers: the arrival counts of the
rates `h × 1920, w × 480, free × 240` over `79872`, weighted by `cellGuardFee`. -/
theorem feeConvArrivals (x : Site) (p : H → ℚ) (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 1) {θ : ℚ}
    (hθ : 0 ≤ θ) (h w free : ℕ)
    (hrates : ((univ : Finset H).toList.map p).Perm
      (probs (rates h w free))) :
    Masks.average (draws (fun j => fill x (centered K H j) (edge K p j))) decode
      (fun g => Moment.fee θ (Masks.pass uniform (realize x) g)) ≤
    dot5 (Uniform2754.ChainDetailed.Product.CellCommon.arrivals h w free)
        (fun t => cellGuardFee (Fintype.card K) t θ) / (79872 : ℚ) ^ (h + w + free) := by
  rw [arrivalsRun, ← runPerm _ hrates]
  exact feeConvRun x p hp hθ

end Close

end Short2755.Primary.RootGame.Alias29.PhysicalRanks
