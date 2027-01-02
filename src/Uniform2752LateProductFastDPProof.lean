import Uniform2752LateProductFastDPRates
import Uniform2754LateProductRoot
import Uniform2754LateProductRates
import Uniform2754LateProductTerminal
import Uniform2754LateProductEndDigits
import Uniform2754LateProductKH
import Uniform2754LateIncompleteBound

/-! Algebraic soundness proof of `Uniform2752LateProductFastDPCore` (`C4+.3`):
lifts `checkAllTriples132 = true` directly to `RootBound` via `root_le` and
`terminal`, with ZERO dependency on `Uniform2754LateProductCosts`, `Last7..28`,
`LastAll`, `RowsN7..28`, `LateProductRows`, `RateWords`, or `RateFixed*`. -/
namespace Uniform2754.LateProduct.FastDP

open Finset
open Uniform2754.LateProduct
open Uniform2754.LateProduct.Fast
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
open Paired.Forest.Single.Prefix.Mixed.Packed
open Paired.Forest.Single.Prefix.Mixed.Ending
open Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts

set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

/-! ### 1. Unpacked 1D and 2D DP certification (`certify_run1D`, `certify_run2D`) -/

private theorem ceilDiv_eq (x d : Nat) : ceilDiv x d = ceilRatio x d := rfl
private theorem scoreOpt_eq (p : Digits.Options) (v e l : Nat) :
    scoreOpt p v e l = Digits.score p v e l := rfl

private def stepNat2D (p : Digits.Options) (G : NatTable) : NatTable :=
  fun e l => ceilRatio (Digits.score p (G e l) (G (e + 1) l) (G e (l + 1))) Digits.unit

private def iterNat2D (p : Digits.Options) (G0 : NatTable) : Nat → NatTable
  | 0 => G0
  | t + 1 => stepNat2D p (iterNat2D p G0 t)

private def maxPriceNat2D (p : Rates) (d : Nat) (G0 : NatTable) : Nat :=
  let f := iterNat2D p.plain G0
  let last := f d 0 0
  let one := if 1 ≤ d then max (single p.y (f (d - 1)) 0 0) (single p.z (f (d - 1)) 0 0) else 0
  let two := if 2 ≤ d then single p.y (single p.z (f (d - 2))) 0 0 else 0
  max last (max one two)

private theorem certify_nat2D {p : Rates} {d u b : Nat} {r : Ratios} {f : Table} {G0 : NatTable}
    (hr : r.safe) (hp : Adequate p r u b) (hi : Under d f (scaled G0)) :
    Certified d u b r f ((maxPriceNat2D p d G0 : ℚ) / 2 ^ 212) := by
  refine ⟨fun t => scaled (iterNat2D p.plain G0 t), ⟨hi, ?_⟩, ?_⟩
  · intro j _ s hs e l _
    obtain ⟨q, hq, hcov⟩ := hp.plain s hs
    refine (single_le hcov (iterNat2D p.plain G0 j) e l).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact Nat.div_le_div_right (Nat.add_le_add_right (score_le hq _ _ _) _)
  · intro ys hy len
    obtain ⟨y, z, rfl⟩ := hy
    unfold extra at len ⊢
    have le (v : Nat) (h : v ≤ maxPriceNat2D p d G0) :
        (v : ℚ) / 2 ^ 212 ≤ (maxPriceNat2D p d G0 : ℚ) / 2 ^ 212 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
    have one (hd : 1 ≤ d) :
        max (single p.y (iterNat2D p.plain G0 (d - 1)) 0 0)
            (single p.z (iterNat2D p.plain G0 (d - 1)) 0 0) ≤ maxPriceNat2D p d G0 := by
      unfold maxPriceNat2D; dsimp only; rw [if_pos hd]; exact le_max_of_le_right (le_max_left _ _)
    by_cases hz : z = 0 <;> by_cases hy : y = 0 <;>
      simp only [hz, hy, if_true, if_false, List.nil_append, List.cons_append, List.length_nil,
        List.length_cons, Nat.sub_zero, run] at len ⊢
    · exact le _ (le_max_left _ _)
    · exact (single_le (hp.y y) _ 0 0).trans (le _ ((le_max_left _ _).trans (one len)))
    · exact (single_le (hp.z z) _ 0 0).trans (le _ ((le_max_right _ _).trans (one len)))
    · have sy := marked_safe hr.2.1 hr.2.2.2.1 2 y
      have sub : Under 1 ((marked 3 z r.z r.pz).step (scaled (iterNat2D p.plain G0 (d - 2))))
          (scaled (single p.z (iterNat2D p.plain G0 (d - 2)))) :=
        fun e l _ => single_le (hp.z z) _ e l
      refine (sub.step sy 0 0 le_rfl).trans ((single_le (hp.y y) _ 0 0).trans (le _ ?_))
      unfold maxPriceNat2D; dsimp only; rw [if_pos (show 2 ≤ d from len)]
      exact le_max_of_le_right (le_max_right _ _)

private theorem stepRow1D_getD (p : Digits.Options) :
    ∀ (xs : List Nat) (e : Nat), e + 1 < xs.length →
      (stepRow1D p xs).getD e 0 =
        ceilRatio (Digits.score p (xs.getD e 0) (xs.getD (e + 1) 0) 0) Digits.unit
  | [], _, he => by simp at he
  | [_], _, he => by simp at he
  | v :: vE :: rest, 0, _ => by simp [stepRow1D, ceilDiv_eq, scoreOpt_eq]
  | v :: vE :: rest, e + 1, he => by
    simp only [List.length_cons] at he
    simpa [stepRow1D] using stepRow1D_getD p (vE :: rest) e (by simp; omega)

private theorem length_stepRow1D (p : Digits.Options) :
    ∀ xs : List Nat, (stepRow1D p xs).length = xs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: vE :: rest => by
    have ih := length_stepRow1D p (vE :: rest)
    simp only [stepRow1D, List.length_cons] at ih ⊢
    omega

private theorem run1D_eq_maxPrice (p : Rates) :
    ∀ (d : Nat) (xs : List Nat) (G0 : NatTable),
      xs.length = d + 1 →
      (∀ e ≤ d, xs.getD e 0 = G0 e 0) →
      (∀ e l, l ≠ 0 → G0 e l = 0) →
      run1D p d xs = maxPriceNat2D p d G0 := by
  have hzero : ∀ (G0 : NatTable), (∀ e l, l ≠ 0 → G0 e l = 0) →
      ∀ t e l, l ≠ 0 → iterNat2D p.plain G0 t e l = 0 := by
    intro G0 h0 t; induction t with
    | zero => exact h0
    | succ t ih =>
      intro e l hl
      simp only [iterNat2D, stepNat2D, ih e l hl, ih (e + 1) l hl, ih e (l + 1) (by omega),
        Digits.score, Digits.Linear.apply, zero_mul, add_zero, max_self, ceilRatio]
      exact Nat.div_eq_of_lt (by decide)
  have hstep_match : ∀ (d : Nat) (xs : List Nat) (G0 : NatTable),
      xs.length = d + 2 →
      (∀ e ≤ d + 1, xs.getD e 0 = G0 e 0) →
      (∀ e l, l ≠ 0 → G0 e l = 0) →
      (stepRow1D p.plain xs).length = d + 1 ∧
      (∀ e ≤ d, (stepRow1D p.plain xs).getD e 0 = stepNat2D p.plain G0 e 0) ∧
      (∀ e l, l ≠ 0 → stepNat2D p.plain G0 e l = 0) := by
    intro d xs G0 hlen hget h0
    refine ⟨by rw [length_stepRow1D, hlen]; omega, fun e he => ?_, fun e l hl => hzero G0 h0 1 e l hl⟩
    rw [stepRow1D_getD p.plain xs e (by omega), hget e (by omega), hget (e + 1) (by omega),
      stepNat2D, h0 e 1 (by decide)]
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro xs G0 hlen hget h0
    match d with
    | 0 =>
      have hx0 : xs.headD 0 = G0 0 0 := by cases xs <;> simp_all
      simp [run1D, maxPriceNat2D, iterNat2D, hx0]
    | 1 =>
      have ⟨_, hs1, _⟩ := hstep_match 0 xs G0 hlen hget h0
      have h0' : xs.headD 0 = G0 0 0 := by cases xs <;> simp_all
      have h1' : xs.tail.headD 0 = G0 1 0 := by
        have := hget 1 le_rfl; cases xs with | nil => simp at hlen | cons _ t => cases t <;> simp_all
      have hl' : (stepRow1D p.plain xs).headD 0 = stepNat2D p.plain G0 0 0 := by
        have := hs1 0 le_rfl; cases h : stepRow1D p.plain xs <;> simp_all
      simp only [run1D, maxPriceNat2D, iterNat2D, hl', h0', h1', if_true, if_false,
        show ¬(2 ≤ 1) by decide, max_zero_right, single, ceilDiv_eq, h0 0 1 (by decide)]
    | 2 =>
      have ⟨hlen1, hs1, hz1⟩ := hstep_match 1 xs G0 hlen hget h0
      have ⟨_, hs2, _⟩ := hstep_match 0 (stepRow1D p.plain xs) (stepNat2D p.plain G0) hlen1 hs1 hz1
      have hhead (l : List Nat) (f : Nat → Nat) (hl : 0 < l.length) (h : l.getD 0 0 = f 0) : l.headD 0 = f 0 := by
        cases l <;> simp_all
      have htail1 (l : List Nat) (f : Nat → Nat) (hl : 1 < l.length) (h : l.getD 1 0 = f 1) : l.tail.headD 0 = f 1 := by
        cases l with | nil => simp at hl | cons _ t => cases t <;> simp_all
      have htail2 (l : List Nat) (f : Nat → Nat) (hl : 2 < l.length) (h : l.getD 2 0 = f 2) : l.tail.tail.headD 0 = f 2 := by
        cases l with | nil => simp at hl | cons _ t => cases t with | nil => simp at hl | cons _ t2 => cases t2 <;> simp_all
      have hxs0 := hhead xs (fun e => G0 e 0) (by omega) (hget 0 (by omega))
      have hxs1 := htail1 xs (fun e => G0 e 0) (by omega) (hget 1 (by omega))
      have hxs2 := htail2 xs (fun e => G0 e 0) (by omega) (hget 2 (by omega))
      have hr10 := hhead _ (fun e => stepNat2D p.plain G0 e 0) (by omega) (hs1 0 (by omega))
      have hr11 := htail1 _ (fun e => stepNat2D p.plain G0 e 0) (by omega) (hs1 1 (by omega))
      have hr20 := hhead _ (fun e => stepNat2D p.plain (stepNat2D p.plain G0) e 0)
        (by rw [length_stepRow1D, hlen1]; omega) (hs2 0 le_rfl)
      have hsz01 : single p.z G0 0 1 = 0 := by
        simp [single, Digits.Linear.apply, h0 0 1 (by decide), h0 1 1 (by decide), h0 0 2 (by decide), ceilRatio]
        exact Nat.div_eq_of_lt (by decide)
      simp only [run1D, maxPriceNat2D, iterNat2D, hr20, hr10, hr11, hxs0, hxs1, hxs2,
        if_true, single, ceilDiv_eq, h0 0 1 (by decide), h0 1 1 (by decide), hz1 0 1 (by decide), hsz01]
    | d' + 3 =>
      have ⟨hlen1, hs1, hz1⟩ := hstep_match (d' + 2) xs G0 hlen hget h0
      rw [run1D, ih (d' + 2) (by omega) (stepRow1D p.plain xs) (stepNat2D p.plain G0) hlen1 hs1 hz1]
      have hiter : ∀ t, iterNat2D p.plain (stepNat2D p.plain G0) t = iterNat2D p.plain G0 (t + 1) := by
        intro t; induction t with | zero => rfl | succ t iht => simp [iterNat2D, iht]
      simp [maxPriceNat2D, hiter]

private theorem stepRow2D_getD (p : Digits.Options) :
    ∀ (r0 r1 : List Nat) (l : Nat), l + 1 < r0.length → l < r1.length →
      (stepRow2D p r0 r1).getD l 0 =
        ceilRatio (Digits.score p (r0.getD l 0) (r1.getD l 0) (r0.getD (l + 1) 0)) Digits.unit
  | [], _, _, h, _ => by simp at h
  | [_], _, _, h, _ => by simp at h
  | _, [], _, _, h => by simp at h
  | v :: vL :: rest0, vE :: rest1, 0, _, _ => by simp [stepRow2D, ceilDiv_eq, scoreOpt_eq]
  | v :: vL :: rest0, vE :: rest1, l + 1, h0, h1 => by
    simp only [List.length_cons] at h0 h1
    simpa [stepRow2D] using stepRow2D_getD p (vL :: rest0) rest1 l (by simp; omega) (by omega)

private theorem length_stepRow2D (p : Digits.Options) :
    ∀ (r0 r1 : List Nat), r0.length = r1.length + 1 → (stepRow2D p r0 r1).length = r1.length
  | [], _, h => by simp at h
  | [_], [], _ => rfl
  | [_], _ :: _, h => by simp at h
  | _ :: vL :: rest0, [], h => by simp at h
  | _ :: vL :: rest0, _ :: rest1, h => by
    simp only [List.length_cons] at h
    simpa [stepRow2D] using length_stepRow2D p (vL :: rest0) rest1 (by simp; omega)

private def triShape (d : Nat) (g : List (List Nat)) : Prop :=
  g.length = d + 1 ∧ ∀ e ≤ d, (g.getD e []).length = d - e + 1

private theorem stepTri2D_spec (p : Digits.Options) (d : Nat) (g : List (List Nat)) (G : NatTable)
    (hsh : triShape (d + 1) g) (hget : ∀ e l, e + l ≤ d + 1 → (g.getD e []).getD l 0 = G e l) :
    triShape d (stepTri2D p g) ∧
    ∀ e l, e + l ≤ d → ((stepTri2D p g).getD e []).getD l 0 = stepNat2D p G e l := by
  have hlen : ∀ (ls : List (List Nat)), (stepTri2D p ls).length = ls.length - 1 := by
    intro ls; induction ls with
    | nil => rfl
    | cons _ t ih => cases t with | nil => rfl | cons r1 rest => simp only [stepTri2D, List.length_cons] at ih ⊢; omega
  have hrow : ∀ (ls : List (List Nat)) (e : Nat), e + 1 < ls.length →
      (stepTri2D p ls).getD e [] = stepRow2D p (ls.getD e []) (ls.getD (e + 1) []) := by
    intro ls; induction ls with
    | nil => intro _ h; simp at h
    | cons _ t ih =>
      intro e he; cases t with
      | nil => simp at he
      | cons r1 rest => cases e with | zero => rfl | succ e' => simpa [stepTri2D] using ih e' (by simp at he ⊢; omega)
  refine ⟨⟨by rw [hlen, hsh.1]; omega, fun e he => ?_⟩, fun e l hel => ?_⟩
  · rw [hrow g e (by rw [hsh.1]; omega)]
    rw [length_stepRow2D p _ _ (by rw [hsh.2 e (by omega), hsh.2 (e + 1) (by omega)]; omega),
      hsh.2 (e + 1) (by omega)]
    omega
  · rw [hrow g e (by rw [hsh.1]; omega),
      stepRow2D_getD p _ _ l (by rw [hsh.2 e (by omega)]; omega) (by rw [hsh.2 (e + 1) (by omega)]; omega),
      hget e l (by omega), hget (e + 1) l (by omega), hget e (l + 1) (by omega), stepNat2D]

private theorem run2D_eq_maxPrice (p : Rates) :
    ∀ (d : Nat) (g : List (List Nat)) (G0 : NatTable),
      triShape d g →
      (∀ e l, e + l ≤ d → (g.getD e []).getD l 0 = G0 e l) →
      run2D p d g = maxPriceNat2D p d G0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro g G0 hsh hget
    have h00 (ls : List (List Nat)) (F : NatTable) (h : triShape 0 ls)
        (hg : ∀ e l, e + l ≤ 0 → (ls.getD e []).getD l 0 = F e l) : (ls.headD []).headD 0 = F 0 0 := by
      have := hg 0 0 le_rfl
      cases ls with | nil => exact absurd h.1 (by decide) | cons r _ => cases r <;> simp_all
    have hget_at (ls : List (List Nat)) (m : Nat) (h : triShape m ls) (e l : Nat) (hel : e + l ≤ m) :
        (ls.getD e []).getD l 0 = (ls.getD e []).getD l 0 := rfl
    match d with
    | 0 =>
      simp [run2D, maxPriceNat2D, iterNat2D, h00 g G0 hsh hget]
    | 1 =>
      have ⟨hsh1, hg1⟩ := stepTri2D_spec p.plain 0 g G0 hsh hget
      have hlast := h00 (stepTri2D p.plain g) (stepNat2D p.plain G0) hsh1 hg1
      have hg00 : (g.headD []).headD 0 = G0 0 0 := by
        have := hget 0 0 (by omega); cases g with | nil => exact absurd hsh.1 (by decide) | cons r _ => cases r <;> simp_all
      have hg01 : (g.headD []).tail.headD 0 = G0 0 1 := by
        have := hget 0 1 (by omega); have hl0 := hsh.2 0 (by omega)
        cases g with | nil => exact absurd hsh.1 (by decide) | cons r _ =>
          cases r with | nil => simp at hl0 | cons _ t => cases t <;> simp_all
      have hg10 : (g.tail.headD []).headD 0 = G0 1 0 := by
        have := hget 1 0 (by omega); have hl1 := hsh.2 1 (by omega)
        cases g with | nil => exact absurd hsh.1 (by decide) | cons _ t =>
          cases t with | nil => exact absurd hsh.1 (by decide) | cons r1 _ => cases r1 <;> simp_all
      simp only [run2D, maxPriceNat2D, iterNat2D, hlast, hg00, hg01, hg10, if_true, if_false,
        show ¬(2 ≤ 1) by decide, max_zero_right, single, ceilDiv_eq]
    | 2 =>
      have ⟨hsh1, hg1⟩ := stepTri2D_spec p.plain 1 g G0 hsh hget
      have ⟨hsh2, hg2⟩ := stepTri2D_spec p.plain 0 (stepTri2D p.plain g) (stepNat2D p.plain G0) hsh1 hg1
      have hlast := h00 _ (stepNat2D p.plain (stepNat2D p.plain G0)) hsh2 hg2
      have hcell00 (ls : List (List Nat)) (m : Nat) (h : triShape (m + 1) ls) (F : NatTable)
          (hg : ∀ e l, e + l ≤ m + 1 → (ls.getD e []).getD l 0 = F e l) : (ls.headD []).headD 0 = F 0 0 := by
        have := hg 0 0 (by omega); cases ls with | nil => exact absurd h.1 (by decide) | cons r _ => cases r <;> simp_all
      have hcell01 (ls : List (List Nat)) (m : Nat) (h : triShape (m + 1) ls) (F : NatTable)
          (hg : ∀ e l, e + l ≤ m + 1 → (ls.getD e []).getD l 0 = F e l) : (ls.headD []).tail.headD 0 = F 0 1 := by
        have := hg 0 1 (by omega); have hl := h.2 0 (by omega)
        cases ls with | nil => exact absurd h.1 (by decide) | cons r _ =>
          cases r with | nil => simp at hl | cons _ t => cases t <;> simp_all
      have hcell10 (ls : List (List Nat)) (m : Nat) (h : triShape (m + 1) ls) (F : NatTable)
          (hg : ∀ e l, e + l ≤ m + 1 → (ls.getD e []).getD l 0 = F e l) : (ls.tail.headD []).headD 0 = F 1 0 := by
        have := hg 1 0 (by omega); have hl := h.2 1 (by omega)
        cases ls with | nil => exact absurd h.1 (by decide) | cons _ t =>
          cases t with | nil => exact absurd h.1 (by decide) | cons r1 _ => cases r1 <;> simp_all
      have hcell02 : (g.headD []).tail.tail.headD 0 = G0 0 2 := by
        have := hget 0 2 (by omega); have hl := hsh.2 0 (by omega)
        cases g with | nil => exact absurd hsh.1 (by decide) | cons r _ =>
          cases r with | nil => simp at hl | cons _ t => cases t with | nil => simp at hl | cons _ t2 => cases t2 <;> simp_all
      have hcell11 : (g.tail.headD []).tail.headD 0 = G0 1 1 := by
        have := hget 1 1 (by omega); have hl := hsh.2 1 (by omega)
        cases g with | nil => exact absurd hsh.1 (by decide) | cons _ t =>
          cases t with | nil => exact absurd hsh.1 (by decide) | cons r1 _ =>
            cases r1 with | nil => simp at hl | cons _ t1 => cases t1 <;> simp_all
      have hcell20 : (g.tail.tail.headD []).headD 0 = G0 2 0 := by
        have := hget 2 0 (by omega); have hl := hsh.2 2 (by omega)
        cases g with | nil => exact absurd hsh.1 (by decide) | cons _ t =>
          cases t with | nil => exact absurd hsh.1 (by decide) | cons _ t2 =>
            cases t2 with | nil => exact absurd hsh.1 (by decide) | cons r2 _ => cases r2 <;> simp_all
      simp only [run2D, maxPriceNat2D, iterNat2D, hlast,
        hcell00 _ 0 hsh1 _ hg1, hcell01 _ 0 hsh1 _ hg1, hcell10 _ 0 hsh1 _ hg1,
        hcell00 g 1 hsh G0 hget, hcell01 g 1 hsh G0 hget, hcell10 g 1 hsh G0 hget,
        hcell02, hcell11, hcell20, if_true, single, ceilDiv_eq]
    | d' + 3 =>
      have ⟨hsh1, hg1⟩ := stepTri2D_spec p.plain (d' + 2) g G0 hsh hget
      rw [run2D, ih (d' + 2) (by omega) (stepTri2D p.plain g) (stepNat2D p.plain G0) hsh1 hg1]
      have hiter : ∀ t, iterNat2D p.plain (stepNat2D p.plain G0) t = iterNat2D p.plain G0 (t + 1) := by
        intro t; induction t with | zero => rfl | succ t iht => simp [iterNat2D, iht]
      simp [maxPriceNat2D, hiter]

/-! ### 2. Unpacked contraction bound (`unpacked_contraction_le`) -/

private theorem upNat_le (x s : Nat) : x ≤ upNat x s * 2 ^ s := by
  have h := Nat.mod_add_div (x + (2 ^ s - 1)) (2 ^ s)
  have z := Nat.mod_lt (x + (2 ^ s - 1)) (by positivity : 0 < 2 ^ s)
  rw [upNat, Nat.shiftRight_eq_div_pow, mul_comm]; omega

private theorem powList_getD (X n a : Nat) (ha : a ≤ n) :
    (powList X n).getD a 0 = X ^ a <<< 64 := by
  have hgo : ∀ (cur rem idx : Nat), idx < rem → (powList.go X cur rem).getD idx 0 = cur * X ^ idx := by
    intro cur rem; induction rem generalizing cur with
    | zero => intro _ h; omega
    | succ rem ih =>
      intro idx hidx; cases idx with
      | zero => simp [powList.go]
      | succ idx' => simp only [powList.go, List.getD_cons_succ]; rw [ih (cur * X) idx' (by omega)]; ring
  have h := hgo (1 <<< 64) (n + 1) a (by omega)
  simpa [powList, Nat.shiftLeft_eq, mul_comm] using h

private theorem buildLanesAtJ_getD (X P n j : Nat) (cF cT : List Nat) (hj : j ≤ n) (r : Nat)
    (hr : r < 4 * (j + 1)) :
    (buildLanesAtJ P (powList X n) cF cT j).getD r 0 =
      let s := r / 4
      let a := j - s
      let cs := (if decide (r % 4 ≥ 2) then cT else cF).getD s 0
      let v := (cs * X ^ a) <<< 64
      if r % 2 = 0 then upNat v (22 * a) else upNat (v * P) (22 * (a + 1)) := by
  have hgo : ∀ (s0 rem : Nat) (cf ct : List Nat) (r' : Nat),
      s0 + rem = j + 1 → r' < 4 * rem →
      (buildLanesAtJ.go P (powList X n) j s0 cf ct rem).getD r' 0 =
        let s := r' / 4
        let a := j - (s0 + s)
        let cs := (if decide (r' % 4 ≥ 2) then ct else cf).getD s 0
        let v := (cs * X ^ a) <<< 64
        if r' % 2 = 0 then upNat v (22 * a) else upNat (v * P) (22 * (a + 1)) := by
    intro s0 rem; induction rem generalizing s0 with
    | zero => intro _ _ _ _ hr'; omega
    | succ rem ih =>
      intro cf ct r' hsum hr'
      unfold buildLanesAtJ.go
      have hpow := powList_getD X n (j - s0) (by omega)
      have hhd (l : List Nat) : l.headD 0 = l.getD 0 0 := by cases l <;> simp
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ 4 ≤ r' by omega) with rfl | rfl | rfl | rfl | h4
      · simp [hpow, hhd, Nat.shiftLeft_eq, mul_assoc]
      · simp [hpow, hhd, Nat.shiftLeft_eq, mul_assoc]
      · simp [hpow, hhd, Nat.shiftLeft_eq, mul_assoc]
      · simp [hpow, hhd, Nat.shiftLeft_eq, mul_assoc]
      · obtain ⟨r2, rfl⟩ := Nat.exists_eq_add_of_le h4
        simp only [show 4 + r2 = r2 + 4 by omega, List.getD_cons_succ]
        rw [ih (s0 + 1) cf.tail ct.tail r2 (by omega) (by omega)]
        have hdiv : (r2 + 4) / 4 = r2 / 4 + 1 := by omega
        have hmod4 : (r2 + 4) % 4 = r2 % 4 := by omega
        have hmod2 : (r2 + 4) % 2 = r2 % 2 := by omega
        have htl (l : List Nat) (i : Nat) : l.tail.getD i 0 = l.getD (i + 1) 0 := by cases l <;> simp
        simp only [hdiv, hmod4, hmod2, show s0 + 1 + r2 / 4 = s0 + (r2 / 4 + 1) by omega]
        cases decide (r2 % 4 ≥ 2) <;> simp [htl]
  simpa [buildLanesAtJ] using hgo 0 (j + 1) cF cT r rfl hr

private theorem dotZip_eq_sum (xs ys : List Nat) (L : Nat) (hL : ys.length = L) :
    dotZip xs ys = ∑ r ∈ range L, xs.getD r 0 * ys.getD r 0 := by
  induction ys generalizing xs L with
  | nil => subst hL; cases xs <;> simp [dotZip]
  | cons y ys ih =>
    cases L with
    | zero => simp at hL
    | succ L' =>
      cases xs with
      | nil => simp [dotZip]
      | cons x xs =>
        simp only [List.length_cons] at hL
        simp only [dotZip, sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
        rw [ih xs L' (by omega)]
        ring

private theorem length_buildLanesAtJ (P : Nat) (xPows cF cT : List Nat) (j : Nat) :
    (buildLanesAtJ P xPows cF cT j).length = 4 * (j + 1) := by
  have hgo : ∀ s0 cf ct rem, (buildLanesAtJ.go P xPows j s0 cf ct rem).length = 4 * rem := by
    intro s0 cf ct rem; induction rem generalizing s0 cf ct with
    | zero => rfl
    | succ rem ih => simp only [buildLanesAtJ.go, List.length_cons, ih]; omega
  exact hgo 0 cF cT (j + 1)

private theorem unpacked_contraction_le {u b k e l n : Nat} {i : Bool} {X P : Nat}
    {cF cT : List Nat} (hu : Width u) (hb : b < 8) (hn : n ≤ 28) (hkel : k + e + l ≤ n)
    (h0 : b = 0 → i = false ∧ e + l = 0)
    (a : LateProduct.Bank) (hx : a.X = (X : ℚ) / 2 ^ 22) (hp : a.P = (P : ℚ) / 2 ^ 22) :
    let ch := buildRates04.getChannel u b i
    let vRow := ((ch.getD e []).getD l []).getD k []
    let lanes := (buildLanesByJ X P cF cT n).getD (k + e + l) []
    contraction K u b k i a (fun o s => ((if o then cT else cF).getD s 0 : ℚ) / 2 ^ 212) e l ≤
      (upNat (dotZip vRow lanes) 368 : ℚ) / 2 ^ 212 := by
  intro ch vRow lanes
  let j := k + e + l
  let L := 4 * (j + 1)
  let D := Dot.unit b j
  have hd : 0 < D := by unfold D Dot.unit FastRows.radix; split_ifs <;> positivity
  have hlanes_eq : lanes = buildLanesAtJ P (powList X n) cF cT j := by
    simp [lanes, buildLanesByJ, List.getD_eq_getElem?_getD, show j < n + 1 by omega]
  have hlanes_len : lanes.length = L := by rw [hlanes_eq]; exact length_buildLanesAtJ P _ cF cT j
  let fut (r : Nat) : ℚ :=
    let s := r / 4
    let o := decide (r % 4 ≥ 2)
    ((if o then cT else cF).getD s 0 : ℚ) / 2 ^ 212 *
      (((X : ℚ) / 2 ^ 22) ^ (j - s) * (if r % 2 = 0 then 1 else (P : ℚ) / 2 ^ 22))
  -- Group contraction into `4 * (j + 1)` lanes
  have hgrp : contraction K u b k i a (fun o s => ((if o then cT else cF).getD s 0 : ℚ) / 2 ^ 212) e l =
      (∑ r ∈ range L, (count u b k (e + l) e i r : ℚ) * fut r) / D := by
    unfold contraction; rw [Nat.add_assoc k e l, mul_comm 4 (k + (e + l) + 1)]
    have hchk : ∀ (f : ℕ → ℚ) (m c : ℕ), ∑ r ∈ range (m * c), f r = ∑ s ∈ range m, ∑ t ∈ range c, f (s * c + t) := by
      intro f m c; induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    change _ = (∑ r ∈ range ((k + (e + l) + 1) * 4), _) / _
    rw [hchk]
    congr 1
    simp_rw [sum_comm (s := range 3) (t := range (k + (e + l) + 1))]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    have div (t : Nat) (ht : t < 4) : (s * 4 + t) / 4 = s := by omega
    have rem (t : Nat) (ht : t < 4) : (s * 4 + t) % 4 = t := by omega
    have low (t : Nat) : (s * 4 + t) % 2 = t % 2 := by omega
    simp only [Fintype.sum_bool, sum_range_succ, sum_range_zero, count, fut, post, hx, hp, premium,
      Nat.add_sub_cancel_left, low, div 0 (by decide), div 1 (by decide), div 2 (by decide), div 3 (by decide),
      rem 0 (by decide), rem 1 (by decide), rem 2 (by decide), rem 3 (by decide), j, Nat.add_assoc]
    norm_num only [Nat.reduceMod, decide_true, decide_false, if_true, if_false, zero_add, Nat.cast_add, add_mul]
    ring
  rw [hgrp]
  have hlane_le (r : Nat) (hr : r < L) : fut r * 2 ^ 276 ≤ (lanes.getD r 0 : ℚ) := by
    rw [hlanes_eq, buildLanesAtJ_getD X P n j cF cT (by omega) r hr]
    have hup (x s : Nat) : (x : ℚ) / 2 ^ s ≤ (upNat x s : ℚ) := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast upNat_le x s
    simp only [fut, Nat.shiftLeft_eq]
    split_ifs
    · refine le_trans ?_ (hup _ _)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul, div_pow]; field_simp; norm_num
    · refine le_trans ?_ (hup _ _)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul, div_pow, pow_succ]; field_simp; norm_num
  have htot : (∑ r ∈ range L, (count u b k (e + l) e i r : ℚ) * fut r) * 2 ^ 580 ≤
      ((dotZip vRow lanes : Nat) : ℚ) * D := by
    rw [dotZip_eq_sum vRow lanes L hlanes_len, sum_mul, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun r hr => ?_
    have hr' := mem_range.mp hr
    have hv := buildRates04_valid (u := u) (b := b) (k := k) (d := e + l) (e := e) (r := r) (i := i)
      hu hb (by omega) (by omega) (by omega) h0
    simp only [Nat.add_sub_cancel_left] at hv
    have hm : (count u b k (e + l) e i r : ℚ) * 2 ^ 304 ≤ (vRow.getD r 0 : ℚ) * D := by
      exact_mod_cast hv
    have hz := hlane_le r hr'
    have hnn : 0 ≤ fut r := by unfold fut; split_ifs <;> positivity
    have ha := mul_le_mul hm hz (by positivity) (by positivity)
    rw [Nat.cast_mul, show (580 : Nat) = 304 + 276 by rfl, pow_add,
      mul_mul_mul_comm (count u b k (e + l) e i r : ℚ) (fut r) (2 ^ 304) (2 ^ 276),
      mul_right_comm (vRow.getD r 0 : ℚ) (D : ℚ) (lanes.getD r 0 : ℚ)]
    exact ha
  have hlast : ((dotZip vRow lanes : Nat) : ℚ) ≤ (upNat (dotZip vRow lanes) 368 : ℚ) * 2 ^ 368 := by
    exact_mod_cast upNat_le (dotZip vRow lanes) 368
  rw [div_le_div_iff₀ (show (0 : ℚ) < D by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < 2 ^ 368 by positivity)
  rw [mul_assoc, ← pow_add, mul_right_comm _ (D : ℚ) _]
  exact htot.trans (mul_le_mul_of_nonneg_right hlast (by positivity))

/-! ### 3. Top-level soundness: `checkAllTriples132 = true → RootBound` -/

private theorem chooseNat_eq : ∀ n < 29, ∀ k < 29, chooseNat n k = Nat.choose n k := by decide

private theorem totalCostList_eq (n u : Nat) (c0 : List Nat) (hn : n ≤ 28) :
    totalCostList n u c0 = ∑ k ∈ range (n + 1), n.choose k * ((u - 1) ^ (n - k) * c0.getD k 0) := by
  have hgo : ∀ (k0 rem : Nat) (xs : List Nat), k0 + rem = n + 1 →
      totalCostList.go n u k0 xs rem =
        ∑ j ∈ range rem, n.choose (k0 + j) * ((u - 1) ^ (n - (k0 + j)) * xs.getD j 0) := by
    intro k0 rem; induction rem generalizing k0 with
    | zero => intros; simp [totalCostList.go]
    | succ rem ih =>
      intro xs hsum
      simp only [totalCostList.go, sum_range_succ', Nat.add_zero]
      rw [ih (k0 + 1) xs.tail (by omega), chooseNat_eq n (by omega) k0 (by omega)]
      have hhd : xs.headD 0 = xs.getD 0 0 := by cases xs <;> simp
      have htl (j : Nat) : xs.tail.getD j 0 = xs.getD (j + 1) 0 := by cases xs <;> simp
      rw [hhd]; congr 1
      refine sum_congr rfl fun j _ => by rw [htl, show k0 + 1 + j = k0 + (j + 1) by omega]
  simpa [totalCostList] using hgo 0 (n + 1) c0 rfl

private theorem allowance_le {v w S : Nat} (h : v + 1 ≤ w) (hs : 2 ^ 212 ≤ S) :
    (v : ℚ) / 2 ^ 212 + 1 / (S : ℚ) ≤ (w : ℚ) / 2 ^ 212 := by
  have hs' : (2 : ℚ) ^ 212 ≤ S := by exact_mod_cast hs
  have hv : (v : ℚ) + 1 ≤ w := by exact_mod_cast h
  refine le_trans (add_le_add_right (one_div_le_one_div_of_le (by positivity) hs') _) ?_
  rw [← add_div]; exact div_le_div_of_nonneg_right hv (by positivity)

private theorem end_scale_ge {n u : Nat} (lo : 7 ≤ n) : 2 ^ 212 ≤ normalizer u n := by
  have d : 2 ^ 20 ≤ (4096 : Nat) ^ n :=
    (show 2 ^ 20 ≤ (4096 : Nat) ^ 7 by decide).trans (Nat.pow_le_pow_right (by decide) lo)
  have h : 1 ≤ denominator 8 n := by change 0 < 4 * (32400 : Nat) ^ (n + 1); positivity
  change 2 ^ 212 ≤ 4096 ^ n * (denominator 8 n * 2 ^ 192)
  exact (show 2 ^ 212 ≤ 2 ^ 20 * (1 * 2 ^ 192) by decide).trans (Nat.mul_le_mul d (Nat.mul_le_mul_right _ h))

private theorem lastEntry_bound {n u c k e : Nat} (a : Params) (i : Bool) :
    finalTable H n u c k a i e 0 ≤
      (ceilRatio (H c k e 0 i false * fastPeak n u c a (k + e) false +
                  H c k e 0 i true * fastPeak n u c a (k + e) true) (4 * 32400 ^ (k + e + 1)) : ℚ) / 2 ^ 212 := by
  let v := fun o => H c k e 0 i o * fastPeak n u c a (k + e) o
  let d := 4 * 32400 ^ (k + e + 1)
  have hd : 0 < d := by unfold d; positivity
  have h : ((v false + v true : Nat) : ℚ) ≤ (ceilRatio (v false + v true) d : ℚ) * (d : ℚ) := by
    rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (ceiling_ge _ _ hd)
  unfold finalTable
  have den : denominator 8 (k + e + 0) = d := rfl
  rw [den, Fintype.sum_bool, Nat.add_zero, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < d), add_comm]
  simpa only [v, Nat.cast_add, Nat.cast_mul] using h

private theorem checkTripleDP_sound {n u c : Nat} (hu : Width u) (lo : 7 ≤ n) (hn : n ≤ 28) (hc : c < 2)
    (hok : checkTripleDP buildRates04 n u c = true) :
    starting u n false (decode (normalizer u n)
      (atBlock u n 8 (allFine n) (finalPage n u c (tariff n u c)) 0).detailed) ≤
      ((price n u c : ℚ) + 1) / 2 ^ 192 := by
  unfold checkTripleDP at hok
  dsimp only at hok
  split_ifs at hok with hsetup
  · cases hok
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.eq_false_iff,
      Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hsetup
    -- Extract `banksOk`, `linksOk`, `fit8`, `priceOk`
    have hbanks : ∀ j < 8, bankOK (proposed n u c (j + 1)) := by
      intro j hj; have := hsetup.1.1; simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at this; exact this j hj
    have hlinks : ∀ j < 7, (proposed n u c (j + 1)).P = (proposed n u c (j + 2)).Q ∧
        (factorsToRates (ordinaryFactors (proposed n u c (j + 1)) (proposed n u c (j + 2))) u (j + 1)).plain.fits := by
      intro j hj; have := hsetup.1.2; simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      exact this j hj
    have hfit8 : (factorsToRates (finalFactors (proposed n u c 8)) u 8).plain.fits := by
      simpa using hsetup.2
    have hprice : totalCostList n u ((synthAllBlocks buildRates04 n u c).headD ([], [])).1 ≤
        (price n u c + 1) * (u ^ n * 2 ^ 20) := of_decide_eq_true hok
    let blocks := synthAllBlocks buildRates04 n u c
    let C : Nat → Cost := fun b i k =>
      let pair := blocks.getD b ([], [])
      (((if i then pair.2 else pair.1).getD k 0 : Nat) : ℚ) / 2 ^ 212
    have hs : 2 ^ 212 ≤ normalizer u n := end_scale_ge lo
    have hlarge : ∀ b, 1 ≤ b → b ≤ 8 → (proposed n u c b).bank.large := by
      intro b hb1 hb8
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have hb := hbanks j (by omega)
      simp only [bankOK] at hb
      simp only [Bank.large, Params.bank, le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ 22), one_mul]
      exact_mod_cast hb
    -- Block 8 terminal domination
    have hdom8 : Dominated n (normalizer u n) (proposed n u c 8).bank (C 8)
        (finalPage n u c (tariff n u c)).detailed := by
      have ha8 : (proposed n u c 8).bank.valid := Bank.large.valid (hlarge 8 (by decide) le_rfl)
      refine terminal ⟨H_eq, H_support, H_zero⟩ (fun _ _ _ _ _ _ _ _ => le_rfl) hu hn hc ha8 ?_
      intro i k hk
      let a8 := proposed n u c 8
      let p8 := factorsToRates (finalFactors a8) u 8
      let G0 : NatTable := fun e l =>
        if l = 0 then ceilRatio (H c k e 0 i false * fastPeak n u c a8 (k + e) false +
          H c k e 0 i true * fastPeak n u c a8 (k + e) true) (4 * 32400 ^ (k + e + 1)) else 0
      have hunder : Under (n - k) (finalTable H n u c k a8 i) (scaled G0) := by
        intro e l _
        by_cases hl : l = 0
        · subst hl; simpa [scaled, G0] using lastEntry_bound a8 i
        · simp [finalTable, H_zero (Nat.pos_of_ne_zero hl), scaled, G0, hl]
      have hcert := certify_nat2D (finalFactors a8).safe (adequate _ u 8 hfit8) hunder
      have hrow8 : ((if i then (blocks.getD 8 ([], [])).2 else (blocks.getD 8 ([], [])).1).getD k 0) =
          maxPriceNat2D p8 (n - k) G0 + 1 := by
        have hblk8 : blocks.getD 8 ([], []) = synthBlock8 n u c := rfl
        rw [hblk8]
        unfold synthBlock8
        have hk' : k < n + 1 := Nat.lt_succ_of_le hk
        cases i <;> simp only [if_true, if_false, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hk', Option.map_some, Option.getD_some]
        all_goals
          rw [run1D_eq_maxPrice p8 (n - k) _ G0 (by simp) (fun e he => ?_) (fun e l hl => by simp [G0, hl])]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show e < n - k + 1 by omega),
            List.getElem?_range (show k + e < n + 1 by omega), Option.map_some, Option.getD_some,
            fastH_eq _ _ hc (show k + e ≤ 28 by omega), G0, if_true]
      obtain ⟨W, hrows, hends⟩ := hcert
      refine ⟨W, hrows, fun ys hy hl => (hends ys hy hl).trans ?_⟩
      change ((maxPriceNat2D p8 (n - k) G0 : ℚ) / 2 ^ 212) ≤ _
      simp only [C, hrow8]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
    -- Blocks 7..0 series
    have hseries : Series K n u (normalizer u n) (fun b => (proposed n u c b).bank) C := by
      refine ⟨hlarge, ?_, fun _ _ _ => by unfold C; positivity, ?_, ?_⟩
      · intro b hb1 hb8
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        change ((proposed n u c (j + 1)).P : ℚ) / 2 ^ 22 = ((proposed n u c (j + 2)).Q : ℚ) / 2 ^ 22
        rw [(hlinks j (by omega)).1]
      · intro b hb1 hb8 i k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        have hstep_eq : blocks.getD (j + 1) ([], []) = stepBlock buildRates04 n u c (j + 1) (blocks.getD (j + 2) ([], [])) := by
          interval_cases j <;> rfl
        let cNext := blocks.getD (j + 2) ([], [])
        let a := proposed n u c (j + 1)
        let dPar := proposed n u c (j + 2)
        let p := factorsToRates (ordinaryFactors a dPar) u (j + 1)
        let ch := buildRates04.getChannel u (j + 1) i
        let lanesByJ := buildLanesByJ dPar.X dPar.P cNext.1 cNext.2 n
        let G0 : NatTable := fun e l =>
          upNat (dotZip (((ch.getD e []).getD l []).getD k []) (lanesByJ.getD (k + e + l) [])) 368
        have hunder : Under (n - k) (contraction K u (j + 1) k i dPar.bank (C (j + 2))) (scaled G0) := by
          intro e l hel
          simpa [scaled, G0, C, cNext, ch, lanesByJ] using
            unpacked_contraction_le (u := u) (b := j + 1) (k := k) (e := e) (l := l) (n := n) (i := i)
              (X := dPar.X) (P := dPar.P) (cF := cNext.1) (cT := cNext.2)
              hu (by omega) hn (by omega) (by omega) dPar.bank rfl rfl
        have hcert := certify_nat2D (ordinaryFactors a dPar).safe (adequate _ u (j + 1) (hlinks j (by omega)).2) hunder
        rw [regularRatio] at hcert
        by_cases hchemp : ch.isEmpty = true
        · have hchnil : ch = [] := List.isEmpty_iff.mp hchemp
          have hG0z : ∀ e l, G0 e l = 0 := fun e l => by simp [G0, hchnil, dotZip, upNat]
          have hmax0 : maxPriceNat2D p (n - k) G0 = 0 := by
            have hiter0 : ∀ t e l, iterNat2D p.plain G0 t e l = 0 := by
              intro t; induction t with
              | zero => exact hG0z
              | succ t iht => intro e l; simp [iterNat2D, stepNat2D, iht, Digits.score, Digits.Linear.apply, ceilRatio]; exact Nat.div_eq_of_lt (by decide)
            have hs0 (q : Digits.Linear) (t e l : Nat) : single q (iterNat2D p.plain G0 t) e l = 0 := by
              simp [single, hiter0, Digits.Linear.apply, ceilRatio]; exact Nat.div_eq_of_lt (by decide)
            have hs02 : single p.y (single p.z (iterNat2D p.plain G0 (n - k - 2))) 0 0 = 0 := by
              simp [single, hiter0, Digits.Linear.apply, ceilRatio]
              have : (0 + (Digits.unit - 1)) / Digits.unit = 0 := Nat.div_eq_of_lt (by decide)
              simp [this]
            simp [maxPriceNat2D, hiter0, hs0, hs02]
          refine ⟨0, by simpa [hmax0] using hcert, ?_⟩
          have hval1 : ((if i then (blocks.getD (j + 1) ([], [])).2 else (blocks.getD (j + 1) ([], [])).1).getD k 0) = 1 := by
            rw [hstep_eq]; unfold stepBlock
            cases i <;> simp [hchemp, List.getD_eq_getElem?_getD, show k < n + 1 by omega]
          simpa [C, hval1] using allowance_le (v := 0) (w := 1) le_rfl hs
        · refine ⟨(maxPriceNat2D p (n - k) G0 : ℚ) / 2 ^ 212, hcert, ?_⟩
          have hval : ((if i then (blocks.getD (j + 1) ([], [])).2 else (blocks.getD (j + 1) ([], [])).1).getD k 0) =
              maxPriceNat2D p (n - k) G0 + 1 := by
            rw [hstep_eq]; unfold stepBlock
            cases i <;>
              simp only [if_true, if_false, hchemp, Bool.false_eq_true, List.getD_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (show k < n + 1 by omega), Option.map_some, Option.getD_some]
            all_goals
              rw [run2D_eq_maxPrice p (n - k) _ G0
                ⟨by simp, fun e he => by simp [List.getD_eq_getElem?_getD, show e < n - k + 1 by omega]⟩
                (fun e l hel => by
                  simp [List.getD_eq_getElem?_getD, show e < n - k + 1 by omega, show l < n - k - e + 1 by omega, G0, ch, lanesByJ, cNext])]
          simpa [C, hval] using allowance_le (v := maxPriceNat2D p (n - k) G0) (w := maxPriceNat2D p (n - k) G0 + 1) le_rfl hs
      · intro k hk
        have hblk0 : blocks.getD 0 ([], []) = (synthBlock0 buildRates04 n u c (blocks.getD 1 ([], [])), []) := rfl
        let c1 := blocks.getD 1 ([], [])
        let d1 := proposed n u c 1
        have hle := unpacked_contraction_le (u := u) (b := 0) (k := k) (e := 0) (l := 0) (n := n) (i := false)
          (X := d1.X) (P := d1.P) (cF := c1.1) (cT := c1.2) hu (by decide) hn (by omega)
          (fun _ => ⟨rfl, rfl⟩) d1.bank rfl rfl
        have hval0 : ((blocks.getD 0 ([], [])).1.getD k 0) =
            upNat (dotZip (((buildRates04.v0.getD 0 []).getD 0 []).getD k [])
              ((buildLanesByJ d1.X d1.P c1.1 c1.2 n).getD k [])) 368 + 1 := by
          rw [hblk0]; unfold synthBlock0
          simp [List.getD_eq_getElem?_getD, show k < n + 1 by omega]
        refine le_trans (add_le_add_right ?_ _) (allowance_le le_rfl hs)
        simpa [C, hval0, Rates04.getChannel, c1, d1] using hle
    -- Apply `root_le` and `average` bound from `hprice`
    have hroot := root_le (B := fun b => (proposed n u c b).bank) (C := C)
      (T := finalPage n u c (tariff n u c)) ⟨subtotal_eq, K_lt⟩ hu hn
      (lt_of_lt_of_le (by positivity) hs) hseries hdom8
    rw [beginningEq] at hroot
    refine hroot.trans ?_
    have up : 0 < u := by rcases hu with rfl | rfl | rfl <;> decide
    have havg : average n u (C 0 false) =
        (totalCostList n u ((blocks.headD ([], [])).1) : ℚ) / 2 ^ 212 / (u : ℚ) ^ n := by
      rw [totalCostList_eq n u _ hn]
      simp only [average, C, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, sum_div, mul_div_assoc]
      rfl
    rw [havg]
    have hpq : (totalCostList n u ((blocks.headD ([], [])).1) : ℚ) ≤
        ((price n u c : ℚ) + 1) * ((u : ℚ) ^ n * 2 ^ 20) := by exact_mod_cast hprice
    refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hpq (by positivity)) (by positivity)) ?_
    field_simp; norm_num

theorem rootBound_of_checkAllTriples132 (hok : checkAllTriples132 = true) : RootBound := by
  intro n u c hu lo hn hc
  unfold checkAllTriples132 at hok
  have hi := List.all_eq_true.mp hok (n - 7) (List.mem_range.mpr (by omega))
  simp only [show n - 7 + 7 = n by omega, Bool.and_eq_true] at hi
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases hu with rfl | rfl | rfl <;> rcases hc01 with rfl | rfl
  · exact checkTripleDP_sound (Or.inl rfl) lo hn hc hi.1.1.1.1.1
  · exact checkTripleDP_sound (Or.inl rfl) lo hn hc hi.1.1.1.1.2
  · exact checkTripleDP_sound (Or.inr (Or.inl rfl)) lo hn hc hi.1.1.1.2
  · exact checkTripleDP_sound (Or.inr (Or.inl rfl)) lo hn hc hi.1.1.2
  · exact checkTripleDP_sound (Or.inr (Or.inr rfl)) lo hn hc hi.1.2
  · exact checkTripleDP_sound (Or.inr (Or.inr rfl)) lo hn hc hi.2

#print axioms rootBound_of_checkAllTriples132

end Uniform2754.LateProduct.FastDP
