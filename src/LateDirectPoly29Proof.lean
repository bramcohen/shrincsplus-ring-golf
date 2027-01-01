import LateDirectPoly29Core
import LateDirectBankDetail
import LateDirectBankPool
import Uniform2754LateProductRateRadix
import Uniform2754LateProductRateSpec
import Alias29FastCDF
import Alias29Chunk
import Alias29FastRowsProof
import Alias29ContactsPairProjectedCode
import Alias29ContactsPairRankLiteEq
import Alias29ContactsPairGatherEval

/-! Algebraic soundness proofs for `LateDirectPoly29Core` (`C4+.1`):
1. `grid_cnt_eq` and `grid_mass_eq`: 4-level `List Nat` block grids equal
   `FastRows.cnt` and `FastEnd.fastMass` (zero evaluation of `FastRows.packed`
   or `FastEnd.projectAll`).
2. `evalPoly_eq_zero_of_eventually`: exact coefficient equality from polynomial
   evaluation for all `R : ℕ` (no bit-width bound needed).
3. `combineAtL_eq_K`: `(ke, ko)` produced by `BoxPoly29` equal `K ... 0 s` and
   `K ... 1 s + K ... 2 s` (ready for both `LateDirectTables` and `FormulaRows`).
4. `fineCertified_of_checkTables` and `poolCertified_of_checkTables`:
   `checkTables04` + `checkTables5` discharge `Certified Bank.detailTable` and
   `Pooled Bank.poolTable` with zero new hypotheses. -/
namespace Uniform2754.LateProduct.Fast.Poly29

open Finset
open Alias29 PairLite
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup

set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

/-! ### 1. Exact `List Int` polynomial evaluation & coefficient uniqueness -/

def evalPoly (R : Int) : Poly → Int
  | [] => 0
  | a :: as => a + R * evalPoly R as

theorem evalPoly_add (R : Int) : ∀ p q : Poly,
    evalPoly R (addPoly p q) = evalPoly R p + evalPoly R q
  | [], ys => by simp [addPoly, evalPoly]
  | x :: xs, [] => by simp [addPoly, evalPoly]
  | x :: xs, y :: ys => by
    simp only [addPoly, evalPoly, evalPoly_add R xs ys]
    ring

theorem evalPoly_map_neg (R : Int) : ∀ p : Poly,
    evalPoly R (p.map (- ·)) = - evalPoly R p
  | [] => by simp [evalPoly]
  | x :: xs => by
    simp only [List.map_cons, evalPoly, evalPoly_map_neg R xs]
    ring

theorem evalPoly_sub (R : Int) : ∀ p q : Poly,
    evalPoly R (subPoly p q) = evalPoly R p - evalPoly R q
  | [], ys => by simp [subPoly, evalPoly, evalPoly_map_neg]
  | x :: xs, [] => by simp [subPoly, evalPoly]
  | x :: xs, y :: ys => by
    simp only [subPoly, evalPoly, evalPoly_sub R xs ys]
    ring

theorem evalPoly_scale (R c : Int) : ∀ p : Poly,
    evalPoly R (scalePoly c p) = c * evalPoly R p
  | [] => by simp [scalePoly, evalPoly]
  | x :: xs => by
    simp only [scalePoly, evalPoly, evalPoly_scale R c xs]
    ring

theorem evalPoly_mulLinAux (R c0 c1 : Int) : ∀ (carry : Int) (p : Poly),
    evalPoly R (mulLinAux c0 c1 carry p) = carry + evalPoly R p * (c0 + c1 * R)
  | carry, [] => by
    unfold mulLinAux
    by_cases h : carry = 0
    · simp [h, evalPoly]
    · simp [h, evalPoly]
  | carry, x :: xs => by
    simp only [mulLinAux, evalPoly, evalPoly_mulLinAux R c0 c1 (x * c1) xs]
    ring

theorem evalPoly_mulLin (R c0 c1 : Int) (p : Poly) :
    evalPoly R (mulLin c0 c1 p) = evalPoly R p * (c0 + c1 * R) := by
  unfold mulLin
  by_cases h : c0 == 0 && c1 == 0
  · simp only [h, if_true, evalPoly]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp only [h, if_false, evalPoly_mulLinAux, zero_add]

theorem evalPoly_mulLinPow (R c0 c1 : Int) : ∀ (n : Nat) (p : Poly),
    evalPoly R (mulLinPow c0 c1 n p) = evalPoly R p * (c0 + c1 * R) ^ n
  | 0, p => by simp [mulLinPow]
  | n + 1, p => by
    rw [mulLinPow, evalPoly_mulLinPow R c0 c1 n, evalPoly_mulLin]
    ring

theorem evalPoly_eq_zero_of_eventually : ∀ (p : Poly),
    (∃ M : Nat, ∀ R : Nat, M ≤ R → evalPoly (R : Int) p = 0) →
    ∀ s, p.getD s 0 = 0
  | [], _, s => by simp
  | a :: as, ⟨M, hM⟩, s => by
    have ha : a = 0 := by
      by_contra hne
      let R := max M (a.natAbs + 1)
      have h0 := hM R (le_max_left _ _)
      simp only [evalPoly] at h0
      have hdvd : (R : Int) ∣ a := ⟨-evalPoly (R : Int) as, by omega⟩
      have hle : R ≤ a.natAbs := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (by simpa using h1)
      omega
    have has : ∀ R : Nat, max M 1 ≤ R → evalPoly (R : Int) as = 0 := by
      intro R hR
      have h0 := hM R (le_trans (le_max_left _ _) hR)
      simp only [evalPoly, ha, zero_add] at h0
      have hR0 : (R : Int) ≠ 0 := by omega
      exact (mul_eq_zero.mp h0).resolve_left hR0
    cases s with
    | zero => simpa using ha
    | succ s' => exact evalPoly_eq_zero_of_eventually as ⟨max M 1, has⟩ s'

theorem evalPoly_ofFn (R : Int) : ∀ (n : Nat) (f : Nat → Int),
    evalPoly R (List.ofFn (fun i : Fin n => f i.val)) = ∑ i ∈ range n, f i * R ^ i
  | 0, f => by simp [evalPoly]
  | n + 1, f => by
    rw [List.ofFn_succ, evalPoly, evalPoly_ofFn R n (fun i => f (i + 1)),
      sum_range_succ', mul_sum]
    simp only [pow_zero, mul_one, pow_succ', mul_left_comm]
    ring

theorem poly_coeff_eq_of_eval_eq (p : Poly) (n : Nat) (f : Nat → Int)
    (h : ∀ R : Nat, evalPoly (R : Int) p = ∑ i ∈ range n, f i * (R : Int) ^ i) :
    ∀ s < n, p.getD s 0 = f s := by
  let q := List.ofFn (fun i : Fin n => f i.val)
  have hzero : ∀ R : Nat, 0 ≤ R → evalPoly (R : Int) (subPoly p q) = 0 := by
    intro R _
    rw [evalPoly_sub, h R, evalPoly_ofFn, sub_self]
  intro s hs
  have hgs := evalPoly_eq_zero_of_eventually (subPoly p q) ⟨0, hzero⟩ s
  have hsub : ∀ (xs ys : Poly) (i : Nat), (subPoly xs ys).getD i 0 = xs.getD i 0 - ys.getD i 0 := by
    intro xs
    induction xs with
    | nil =>
      intro ys i
      induction ys generalizing i with
      | nil => simp [subPoly]
      | cons y ys ih =>
        cases i <;> simp [subPoly, ih]
    | cons x xs ih =>
      intro ys i
      cases ys with
      | nil => cases i <;> simp [subPoly]
      | cons y ys =>
        cases i with
        | zero => simp [subPoly]
        | succ i' => simpa [subPoly] using ih ys i'
  rw [hsub] at hgs
  have hq : q.getD s 0 = f s := by
    simp [q, List.getD_eq_getElem?_getD, hs]
  omega

/-! ### 2. `PolyVec` pointwise evaluation lemmas -/

theorem getD_addVec (v1 v2 : PolyVec) (k : Nat) (R : Int) :
    evalPoly R ((addVec v1 v2).getD k []) = evalPoly R (v1.getD k []) + evalPoly R (v2.getD k []) := by
  induction v1 generalizing v2 k with
  | nil => simp [addVec, evalPoly]
  | cons x xs ih =>
    cases v2 with
    | nil => simp [addVec, evalPoly]
    | cons y ys =>
      cases k with
      | zero => simp [addVec, evalPoly_add]
      | succ k' => simpa [addVec] using ih ys k'

theorem getD_subVec (v1 v2 : PolyVec) (k : Nat) (R : Int) :
    evalPoly R ((subVec v1 v2).getD k []) = evalPoly R (v1.getD k []) - evalPoly R (v2.getD k []) := by
  induction v1 generalizing v2 k with
  | nil =>
    induction v2 generalizing k with
    | nil => simp [subVec, evalPoly]
    | cons y ys ih =>
      cases k with
      | zero => simp [subVec, evalPoly, evalPoly_map_neg]
      | succ k' => simpa [subVec] using ih k'
  | cons x xs ih =>
    cases v2 with
    | nil => simp [subVec, evalPoly]
    | cons y ys =>
      cases k with
      | zero => simp [subVec, evalPoly_sub]
      | succ k' => simpa [subVec] using ih ys k'

theorem getD_scaleVec (c : Int) (v : PolyVec) (k : Nat) (R : Int) :
    evalPoly R ((scaleVec c v).getD k []) = c * evalPoly R (v.getD k []) := by
  unfold scaleVec
  split_ifs with h0 h1
  · simp only [beq_iff_eq] at h0; simp [h0, evalPoly]
  · simp only [beq_iff_eq] at h1; simp [h1]
  · induction v generalizing k with
    | nil => simp [evalPoly]
    | cons x xs ih =>
      cases k with
      | zero => simp [evalPoly_scale]
      | succ k' => simpa using ih k'

theorem getD_mulLinVec (c0 c1 : Int) (v : PolyVec) (k : Nat) (R : Int) :
    evalPoly R ((mulLinVec c0 c1 v).getD k []) = evalPoly R (v.getD k []) * (c0 + c1 * R) := by
  unfold mulLinVec
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2, evalPoly]
  · induction v generalizing k with
    | nil => simp [evalPoly]
    | cons x xs ih =>
      cases k with
      | zero => simp [evalPoly_mulLin]
      | succ k' => simpa using ih k'

theorem getD_stepK (c0 c1 : Int) : ∀ (n : Nat) (cur : Poly) (k : Nat) (R : Int),
    k < n → evalPoly R ((stepK c0 c1 n cur).getD k []) = evalPoly R cur * (c0 + c1 * R) ^ k
  | 0, _, _, _, hk => by omega
  | n + 1, cur, 0, R, _ => by simp [stepK]
  | n + 1, cur, k + 1, R, hk => by
    simp only [stepK, List.getD_cons_succ]
    rw [getD_stepK c0 c1 n (mulLin c0 c1 cur) k R (by omega), evalPoly_mulLin]
    ring

theorem getD_take_eq {α : Type} (xs : List α) (n k : Nat) (d : α) (hk : k < n) :
    (xs.take n).getD k d = xs.getD k d := by
  induction xs generalizing n k with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases k with
      | zero => simp
      | succ k' => simpa using ih n' k' (by omega)

/-! ### 3. BlockGrid algebraic equivalence (`grid_cnt_eq`, `grid_mass_eq`) -/

theorem length_listModify {α : Type} : ∀ (xs : List α) (i : Nat) (f : α → α),
    (listModify xs i f).length = xs.length
  | [], _, _ => rfl
  | _ :: xs, 0, _ => rfl
  | _ :: xs, i + 1, f => by simp [listModify, length_listModify xs i f]

theorem getD_listModify {α : Type} : ∀ (xs : List α) (i j : Nat) (f : α → α) (d : α),
    i < xs.length →
    (listModify xs i f).getD j d = if j = i then f (xs.getD j d) else xs.getD j d
  | [], _, _, _, _, hi => by simp at hi
  | x :: xs, 0, 0, f, d, _ => by simp [listModify]
  | x :: xs, 0, j + 1, f, d, _ => by simp [listModify]
  | x :: xs, i + 1, 0, f, d, _ => by simp [listModify]
  | x :: xs, i + 1, j + 1, f, d, hi => by
    simp only [List.length_cons] at hi
    simpa [listModify] using getD_listModify xs i j f d (by omega)

theorem getD_listModify_nat (xs : List Nat) (i j : Nat) (f : Nat → Nat) (hi : i < xs.length) :
    (listModify xs i f).getD j 0 = if j = i then f (xs.getD j 0) else xs.getD j 0 :=
  getD_listModify xs i j f 0 hi

theorem getD_addL1 (xs ys : List Nat) (i : Nat) :
    (addL1 xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp [addL1]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addL1]
    | cons y ys =>
      cases i with
      | zero => simp [addL1]
      | succ i' => simpa [addL1] using ih ys i'

theorem getD_addL2 (xs ys : List (List Nat)) (i j : Nat) :
    ((addL2 xs ys).getD i []).getD j 0 = (xs.getD i []).getD j 0 + (ys.getD i []).getD j 0 := by
  induction xs generalizing ys i with
  | nil => simp [addL2]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addL2]
    | cons y ys =>
      cases i with
      | zero => simp [addL2, getD_addL1]
      | succ i' => simpa [addL2] using ih ys i'

theorem getD_addL3 (xs ys : List (List (List Nat))) (i j k : Nat) :
    (((addL3 xs ys).getD i []).getD j []).getD k 0 =
      ((xs.getD i []).getD j []).getD k 0 + ((ys.getD i []).getD j []).getD k 0 := by
  induction xs generalizing ys i with
  | nil => simp [addL3]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addL3]
    | cons y ys =>
      cases i with
      | zero => simp [addL3, getD_addL2]
      | succ i' => simpa [addL3] using ih ys i'

theorem length_prefGo {α : Type} (add : α → α → α) : ∀ (acc : α) (xs : List α),
    (prefGo add acc xs).length = xs.length
  | _, [] => rfl
  | acc, x :: xs => by simp [prefGo, length_prefGo add (add acc x) xs]

theorem getD_prefGo_hom {α : Type} (add : α → α → α) (proj : α → Nat) (d : α)
    (hadd : ∀ a b, proj (add a b) = proj a + proj b) :
    ∀ (acc : α) (xs : List α) (i : Nat), i < xs.length →
      proj ((prefGo add acc xs).getD i d) = proj acc + ∑ j ∈ range i, proj (xs.getD j d)
  | _, [], _, hi => by simp at hi
  | acc, x :: xs, 0, _ => by simp [prefGo]
  | acc, x :: xs, i + 1, hi => by
    simp only [List.length_cons] at hi
    simp only [prefGo, List.getD_cons_succ]
    rw [getD_prefGo_hom add proj d hadd (add acc x) xs i (by omega), hadd, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

theorem foldl_hom {α : Type} (add : α → α → α) (proj : α → Nat) (d : α)
    (hadd : ∀ a b, proj (add a b) = proj a + proj b) :
    ∀ (acc : α) (xs : List α),
      proj (xs.foldl add acc) = proj acc + ∑ j ∈ range xs.length, proj (xs.getD j d)
  | acc, [] => by simp
  | acc, x :: xs => by
    simp only [List.foldl_cons, List.length_cons, sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ]
    rw [foldl_hom add proj d hadd (add acc x) xs, hadd]
    omega

theorem getD_sumToN_hom {α : Type} (add : α → α → α) (z d : α) (proj : α → Nat)
    (hadd : ∀ a b, proj (add a b) = proj a + proj b) (hz : proj z = 0)
    (n : Nat) (xs : List α) (hn : n < xs.length) (i : Nat) :
    proj ((sumToN add z n xs).getD i d) =
      if i = n then ∑ j ∈ range n, proj (xs.getD j d) else proj (xs.getD i d) := by
  unfold sumToN
  rw [getD_listModify xs n i _ d hn]
  split_ifs with hi
  · rw [foldl_hom add proj d hadd z (xs.take n), hz, zero_add,
      List.length_take, Nat.min_eq_left (by omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [getD_take_eq xs n j d (mem_range.mp hj)]
  · rfl

private theorem getD_replicate_nat (n i : Nat) : (List.replicate n 0).getD i 0 = 0 := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

private theorem get4_zero4 (x y z w : Nat) : get4 zero4 x y z w = 0 := by
  simp only [get4, zero4]
  by_cases hx : x < 10
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hx, if_true, Option.getD_some]
    by_cases hy : y < 10
    · simp only [List.getElem?_replicate, hy, if_true, Option.getD_some]
      by_cases hz : z < 10
      · simp only [List.getElem?_replicate, hz, if_true, Option.getD_some]
        by_cases hw : w < 10 <;> simp [hw]
      · simp [hz]
    · simp [hy]
  · simp [hx]

private def shape10 (g : List (List (List (List Nat)))) : Prop :=
  g.length = 10 ∧
  ∀ x < 10, (g.getD x []).length = 10 ∧
  ∀ y < 10, ((g.getD x []).getD y []).length = 10 ∧
  ∀ z < 10, (((g.getD x []).getD y []).getD z []).length = 10

private theorem shape10_zero4 : shape10 zero4 := by
  refine ⟨by simp [zero4], fun x hx => ⟨?_, fun y hy => ⟨?_, fun z hz => ?_⟩⟩⟩ <;>
    simp [zero4, List.getD_eq_getElem?_getD, hx, hy, hz]

private theorem shape10_inc4 {g : List (List (List (List Nat)))} (hg : shape10 g)
    (a b c d : Nat) : shape10 (inc4 g a b c d) := by
  obtain ⟨h0, h1⟩ := hg
  refine ⟨by simp [inc4, length_listModify, h0], fun x hx => ?_⟩
  by_cases ha : a < 10
  · rw [inc4, getD_listModify g a x _ [] (by omega)]
    split_ifs with hxa
    · subst hxa
      obtain ⟨hx1, hx2⟩ := h1 x hx
      refine ⟨by simp [length_listModify, hx1], fun y hy => ?_⟩
      by_cases hb : b < 10
      · rw [getD_listModify _ b y _ [] (by omega)]
        split_ifs with hyb
        · subst hyb
          obtain ⟨hy1, hy2⟩ := hx2 y hy
          refine ⟨by simp [length_listModify, hy1], fun z hz => ?_⟩
          by_cases hc : c < 10
          · rw [getD_listModify _ c z _ [] (by omega)]
            split_ifs with hzc
            · subst hzc; simp [length_listModify, hy2 z hz]
            · exact hy2 z hz
          · have hno : ∀ {α} (xs : List α) (k : Nat) (f : α → α), xs.length ≤ k → listModify xs k f = xs := by
              intro α xs; induction xs with
              | nil => intros; rfl
              | cons _ _ ih => intro k f hk; cases k with | zero => simp at hk | succ k' => simp [listModify, ih k' f (by simpa using hk)]
            rw [hno _ c _ (by omega)]; exact hy2 z hz
        · exact hx2 y hy
      · have hno : ∀ {α} (xs : List α) (k : Nat) (f : α → α), xs.length ≤ k → listModify xs k f = xs := by
          intro α xs; induction xs with
          | nil => intros; rfl
          | cons _ _ ih => intro k f hk; cases k with | zero => simp at hk | succ k' => simp [listModify, ih k' f (by simpa using hk)]
        rw [hno _ b _ (by omega)]; exact hx2 y hy
    · exact h1 x hx
  · have hno : ∀ {α} (xs : List α) (k : Nat) (f : α → α), xs.length ≤ k → listModify xs k f = xs := by
      intro α xs; induction xs with
      | nil => intros; rfl
      | cons _ _ ih => intro k f hk; cases k with | zero => simp at hk | succ k' => simp [listModify, ih k' f (by simpa using hk)]
    rw [inc4, hno g a _ (by omega)]; exact h1 x hx

private theorem get4_inc4 {g : List (List (List (List Nat)))} (hg : shape10 g)
    {a b c d : Nat} (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10)
    (x y z w : Nat) :
    get4 (inc4 g a b c d) x y z w =
      get4 g x y z w + if x = a ∧ y = b ∧ z = c ∧ w = d then 1 else 0 := by
  obtain ⟨h0, h1⟩ := hg
  unfold get4 inc4
  rw [getD_listModify g a x _ [] (by omega)]
  split_ifs with hxa
  · subst hxa
    obtain ⟨hx1, hx2⟩ := h1 x ha
    rw [getD_listModify _ b y _ [] (by omega)]
    split_ifs with hyb
    · subst hyb
      obtain ⟨hy1, hy2⟩ := hx2 y hb
      rw [getD_listModify _ c z _ [] (by omega)]
      split_ifs with hzc
      · subst hzc
        rw [getD_listModify _ d w _ 0 (by rw [hy2 z hc]; exact hd)]
        split_ifs with hwd <;> simp [hwd]
      · simp [hzc]
    · simp [hyb]
  · simp [hxa]

private theorem word_digit_lt (b : Nat) (j : Nat) (hj : j < Paths.radix b) (i : Fin 4) :
    Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) i.val ≤ Paths.cap b := by
  have hb := Paths.bounded b ⟨j, hj⟩ (4 * b + i.val)
  simpa [Paths.digitAt, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt i.isLt] using hb

private theorem cap_le_eight (b : Nat) : Paths.cap b ≤ 8 := by
  unfold Paths.cap; split_ifs <;> decide

private theorem grid_params_eq (b : Nat) :
    gridRadix b = Paths.radix b ∧ gridCap b = Paths.cap b ∧ gridLookup b = Paths.lookup b := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

private theorem hist4_spec (b : Nat) :
    ∀ m ≤ Paths.radix b,
      shape10 (buildHistAux (Paths.lookup b) m) ∧
      ∀ x y z w,
        get4 (buildHistAux (Paths.lookup b) m) x y z w =
          ((range m).filter (fun j =>
            Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 0 = x ∧
            Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 1 = y ∧
            Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 2 = z ∧
            Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 3 = w)).card
  | 0, _ => ⟨shape10_zero4, fun x y z w => by simp [buildHistAux, get4_zero4]⟩
  | m + 1, hm => by
    obtain ⟨hsh, hget⟩ := hist4_spec b m (by omega)
    have hcap := cap_le_eight b
    have h0 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 0 < 10 :=
      Nat.lt_of_le_of_lt (word_digit_lt b m (by omega) 0) (by omega)
    have h1 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 1 < 10 :=
      Nat.lt_of_le_of_lt (word_digit_lt b m (by omega) 1) (by omega)
    have h2 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 2 < 10 :=
      Nat.lt_of_le_of_lt (word_digit_lt b m (by omega) 2) (by omega)
    have h3 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 3 < 10 :=
      Nat.lt_of_le_of_lt (word_digit_lt b m (by omega) 3) (by omega)
    refine ⟨shape10_inc4 hsh _ _ _ _, fun x y z w => ?_⟩
    rw [buildHistAux, get4_inc4 hsh h0 h1 h2 h3 x y z w, hget x y z w,
      range_add_one, filter_insert]
    by_cases heq :
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 0 = x ∧
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 1 = y ∧
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 2 = z ∧
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 3 = w
    · have h1' : x = Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 0 ∧
          y = Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 1 ∧
          z = Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 2 ∧
          w = Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 3 :=
        ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩
      simp [heq, h1', Finset.card_insert_of_not_mem]
    · have h1' : ¬(x = Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 0 ∧
          y = Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 1 ∧
          z = Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 2 ∧
          w = Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 3) := fun h =>
        heq ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
      simp [heq, h1']

theorem grid_cnt_eq (b x y z w : Nat)
    (hx : x ≤ FastRows.cap b + 1) (hy : y ≤ FastRows.cap b + 1)
    (hz : z ≤ FastRows.cap b + 1) (hw : w ≤ FastRows.cap b + 1) :
    (buildBlockGrid b).getCnt x y z w = FastRows.cnt b x y z w := by
  have hcap : Paths.cap b ≤ 8 := cap_le_eight b
  have hcap_eq : FastRows.cap b = Paths.cap b := rfl
  have hx10 : x < 10 := by omega
  have hy10 : y < 10 := by omega
  have hz10 : z < 10 := by omega
  have hw10 : w < 10 := by omega
  obtain ⟨hsh, hget⟩ := hist4_spec b (Paths.radix b) le_rfl
  obtain ⟨h0, h1⟩ := hsh
  have hgp := grid_params_eq b
  -- Step 1: evaluate the 4D prefix sum
  have hcnt : (buildBlockGrid b).getCnt x y z w =
      ∑ a ∈ range x, ∑ c ∈ range y, ∑ d ∈ range z, ∑ e ∈ range w,
        get4 (buildHistAux (Paths.lookup b) (Paths.radix b)) a c d e := by
    unfold BlockGrid.getCnt buildBlockGrid get4
    rw [hgp.1, hgp.2.2]
    set h := buildHistAux (Paths.lookup b) (Paths.radix b)
    set c3 := h.map (fun g1 => g1.map (fun g2 => g2.map pref1))
    set c2 := c3.map (fun g1 => g1.map pref2)
    set c1 := c2.map pref3
    have hc1len : c1.length = 10 := by simp [c1, c2, c3, h0]
    have hp4 := getD_prefGo_hom addL3 (fun t => ((t.getD y []).getD z []).getD w 0) []
      (fun a b => getD_addL3 a b y z w)
      (List.replicate 10 (List.replicate 10 (List.replicate 10 0))) c1 x (by omega)
    have hrep3 : (((List.replicate 10 (List.replicate 10 (List.replicate 10 0))).getD y []).getD z []).getD w 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hy10, hz10, hw10]
    rw [pref4, hp4, hrep3, zero_add]
    refine sum_congr rfl fun a ha => ?_
    have ha10 : a < 10 := Nat.lt_trans (mem_range.mp ha) hx10
    have hc1a : c1.getD a [] = pref3 (c2.getD a []) := by
      simp [c1, List.getD_eq_getElem?_getD, hc1len, c2, c3, h0, ha10]
    rw [hc1a]
    have hc2a_len : (c2.getD a []).length = 10 := by
      simp [c2, c3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1]
    have hp3 := getD_prefGo_hom addL2 (fun t => (t.getD z []).getD w 0) []
      (fun u v => getD_addL2 u v z w)
      (List.replicate 10 (List.replicate 10 0)) (c2.getD a []) y (by omega)
    have hrep2 : ((List.replicate 10 (List.replicate 10 0)).getD z []).getD w 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hz10, hw10]
    rw [pref3, hp3, hrep2, zero_add]
    refine sum_congr rfl fun c hc => ?_
    have hc10 : c < 10 := Nat.lt_trans (mem_range.mp hc) hy10
    have hc2ac : (c2.getD a []).getD c [] = pref2 ((c3.getD a []).getD c []) := by
      simp [c2, c3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10]
    rw [hc2ac]
    have hc3ac_len : ((c3.getD a []).getD c []).length = 10 := by
      simp [c3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10, ((h1 a ha10).2 c hc10).1]
    have hp2 := getD_prefGo_hom addL1 (fun t => t.getD w 0) []
      (fun u v => getD_addL1 u v w)
      (List.replicate 10 0) ((c3.getD a []).getD c []) z (by omega)
    rw [pref2, hp2, getD_replicate_nat, zero_add]
    refine sum_congr rfl fun d hd => ?_
    have hd10 : d < 10 := Nat.lt_trans (mem_range.mp hd) hz10
    have hc3acd : ((c3.getD a []).getD c []).getD d [] = pref1 (((h.getD a []).getD c []).getD d []) := by
      simp [c3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10, ((h1 a ha10).2 c hc10).1, hd10]
    rw [hc3acd]
    have hh_len : (((h.getD a []).getD c []).getD d []).length = 10 := ((h1 a ha10).2 c hc10).2 d hd10
    have hp1 := getD_prefGo_hom (· + ·) id 0 (fun _ _ => rfl) 0 (((h.getD a []).getD c []).getD d []) w (by omega)
    simpa [pref1] using hp1
  -- Step 2: equate the 4D sum of histogram cards to `Contacts.admitted`
  rw [hcnt, Paths.cntFast]
  let m : Quad := ![x, y, z, w]
  have hm : ∀ i : Fin 4, m i ≤ Paths.cap b + 1 := by
    intro i; fin_cases i <;> simpa [m, hcap_eq] using ‹_›
  change _ = Paths.cnt b (m 0) (m 1) (m 2) (m 3)
  rw [Paths.cnt_eq b m hm, Paths.exactCount b m hm]
  simp_rw [hget]
  -- Swap sum of filter-cards to card of filtered Fin (radix b)
  unfold Contacts.admitted
  have hcard :
      ∑ a ∈ range x, ∑ c ∈ range y, ∑ d ∈ range z, ∑ e ∈ range w,
        ((range (Paths.radix b)).filter (fun j =>
          Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 0 = a ∧
          Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 1 = c ∧
          Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 2 = d ∧
          Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 3 = e)).card =
      ((range (Paths.radix b)).filter (fun j =>
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 0 < x ∧
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 1 < y ∧
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 2 < z ∧
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 3 < w)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    -- Collapse indicator over a, c, d, e
    have ind (j : Nat) :
        ∑ a ∈ range x, ∑ c ∈ range y, ∑ d ∈ range z, ∑ e ∈ range w,
          (if Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 0 = a ∧
              Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 1 = c ∧
              Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 2 = d ∧
              Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 3 = e then 1 else 0) =
        if Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 0 < x ∧
           Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 1 < y ∧
           Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 2 < z ∧
           Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 3 < w then 1 else 0 := by
      simp only [ite_and, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs <;> rfl
    rw [← Finset.sum_comm]
    have swap4 (F : Nat → Nat → Nat → Nat → Nat → Nat) :
        ∑ a ∈ range x, ∑ c ∈ range y, ∑ d ∈ range z, ∑ e ∈ range w, ∑ j ∈ range (Paths.radix b), F a c d e j =
        ∑ j ∈ range (Paths.radix b), ∑ a ∈ range x, ∑ c ∈ range y, ∑ d ∈ range z, ∑ e ∈ range w, F a c d e j := by
      rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
    rw [swap4]
    exact sum_congr rfl fun j _ => ind j
  rw [hcard]
  rw [← Fin.sum_univ_eq_sum_range]
  -- Match `Fin (Paths.radix b)` filter cardinality
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hcond :
      (Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 0 < x ∧
       Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 1 < y ∧
       Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 2 < z ∧
       Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 3 < w) ↔
      (∀ i : Fin 4, Paths.digitAt b j (4 * b + i.val) < m i) := by
    constructor
    · intro h i
      fin_cases i <;>
        simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using
          (by first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using h 0
      · simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using h 1
      · simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using h 2
      · simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using h 3
  simp [hcond]

theorem grid_mass_eq (b x y z w : Nat)
    (hx : x ≤ FastRows.cap b + 1) (hy : y ≤ FastRows.cap b + 1)
    (hz : z ≤ FastRows.cap b + 1) (hw : w ≤ FastRows.cap b + 1) :
    (buildBlockGrid b).getMass x y z w = FastEnd.fastMass b x y z w := by
  have hcap : Paths.cap b ≤ 8 := cap_le_eight b
  have hcap_eq : FastRows.cap b = Paths.cap b := rfl
  let n := Paths.cap b + 1
  have hn10 : n < 10 := by omega
  have hx10 : x < 10 := by omega
  have hy10 : y < 10 := by omega
  have hz10 : z < 10 := by omega
  have hw10 : w < 10 := by omega
  obtain ⟨hsh, hget⟩ := hist4_spec b (Paths.radix b) le_rfl
  obtain ⟨h0, h1⟩ := hsh
  have hgp := grid_params_eq b
  -- Evaluate the 4D sumToN passes
  have hmass : (buildBlockGrid b).getMass x y z w =
      ∑ a ∈ (if x = n then range n else {x}),
      ∑ c ∈ (if y = n then range n else {y}),
      ∑ d ∈ (if z = n then range n else {z}),
      ∑ e ∈ (if w = n then range n else {w}),
        get4 (buildHistAux (Paths.lookup b) (Paths.radix b)) a c d e := by
    unfold BlockGrid.getMass buildBlockGrid get4
    rw [hgp.1, hgp.2.1, hgp.2.2]
    set h := buildHistAux (Paths.lookup b) (Paths.radix b)
    set m3 := h.map (fun g1 => g1.map (fun g2 => g2.map (sumN1 n)))
    set m2 := m3.map (fun g1 => g1.map (sumN2 n))
    set m1 := m2.map (sumN3 n)
    have hm1len : m1.length = 10 := by simp [m1, m2, m3, h0]
    have hrep3 : (((List.replicate 10 (List.replicate 10 (List.replicate 10 0))).getD y []).getD z []).getD w 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hy10, hz10, hw10]
    have hs4 := getD_sumToN_hom addL3 (List.replicate 10 (List.replicate 10 (List.replicate 10 0))) []
      (fun t => ((t.getD y []).getD z []).getD w 0) (fun a b => getD_addL3 a b y z w) hrep3 n m1 (by omega) x
    rw [sumN4, hs4]
    have step4 : ∀ a < 10,
        (((m1.getD a []).getD y []).getD z []).getD w 0 =
        ∑ c ∈ (if y = n then range n else {y}),
        ∑ d ∈ (if z = n then range n else {z}),
        ∑ e ∈ (if w = n then range n else {w}),
          get4 h a c d e := by
      intro a ha10
      have hm1a : m1.getD a [] = sumN3 n (m2.getD a []) := by
        simp [m1, m2, m3, List.getD_eq_getElem?_getD, h0, ha10]
      rw [hm1a]
      have hm2a_len : (m2.getD a []).length = 10 := by
        simp [m2, m3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1]
      have hrep2 : ((List.replicate 10 (List.replicate 10 0)).getD z []).getD w 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hz10, hw10]
      have hs3 := getD_sumToN_hom addL2 (List.replicate 10 (List.replicate 10 0)) []
        (fun t => (t.getD z []).getD w 0) (fun u v => getD_addL2 u v z w) hrep2 n (m2.getD a []) (by omega) y
      rw [sumN3, hs3]
      have step3 : ∀ c < 10,
          (((m2.getD a []).getD c []).getD z []).getD w 0 =
          ∑ d ∈ (if z = n then range n else {z}),
          ∑ e ∈ (if w = n then range n else {w}),
            get4 h a c d e := by
        intro c hc10
        have hm2ac : (m2.getD a []).getD c [] = sumN2 n ((m3.getD a []).getD c []) := by
          simp [m2, m3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10]
        rw [hm2ac]
        have hm3ac_len : ((m3.getD a []).getD c []).length = 10 := by
          simp [m3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10, ((h1 a ha10).2 c hc10).1]
        have hs2 := getD_sumToN_hom addL1 (List.replicate 10 0) []
          (fun t => t.getD w 0) (fun u v => getD_addL1 u v w) (getD_replicate_nat 10 w)
          n ((m3.getD a []).getD c []) (by omega) z
        rw [sumN2, hs2]
        have step2 : ∀ d < 10,
            (((m3.getD a []).getD c []).getD d []).getD w 0 =
            ∑ e ∈ (if w = n then range n else {w}), get4 h a c d e := by
          intro d hd10
          have hm3acd : ((m3.getD a []).getD c []).getD d [] = sumN1 n (((h.getD a []).getD c []).getD d []) := by
            simp [m3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10, ((h1 a ha10).2 c hc10).1, hd10]
          rw [hm3acd]
          have hh_len : (((h.getD a []).getD c []).getD d []).length = 10 := ((h1 a ha10).2 c hc10).2 d hd10
          have hs1 := getD_sumToN_hom (· + ·) 0 0 id (fun _ _ => rfl) rfl
            n (((h.getD a []).getD c []).getD d []) (by omega) w
          rw [sumN1]
          split_ifs with hw_n
          · simpa [hw_n, get4] using hs1
          · simpa [hw_n, get4] using hs1
        split_ifs with hz_n
        · refine sum_congr rfl fun d hd => step2 d (Nat.lt_trans (mem_range.mp hd) hn10)
        · simpa using step2 z hz10
      split_ifs with hy_n
      · refine sum_congr rfl fun c hc => step3 c (Nat.lt_trans (mem_range.mp hc) hn10)
      · simpa using step3 y hy10
    split_ifs with hx_n
    · refine sum_congr rfl fun a ha => step4 a (Nat.lt_trans (mem_range.mp ha) hn10)
    · simpa using step4 x hx10
  -- Equate to `FastEnd.fastMass` via `massLite`, `projectMassEq`, `projectionPrice`
  rw [hmass, massLite]
  let t : Projected := ![⟨x, hx10⟩, ⟨y, hy10⟩, ⟨z, hz10⟩, ⟨w, hw10⟩]
  have ht : ∀ i : Fin 4, projVec t i ≤ 9 := fun i => Nat.le_of_lt_succ (t i).isLt
  have hfm : fastMass b x y z w = projectMass b (projVec t) := by
    have := (projectMassEq b (projVec t) ht).symm
    simpa [t, projVec] using this
  rw [hfm, projectionPrice b t]
  -- Count `(j, mask)` with `project b (j, mask) = t`:
  -- Every `j` has digits `< n`, so `mask i = decide (t i < n)` is uniquely determined by `t`!
  let mk : Masks.Mask := fun i => decide ((t i).val < n)
  have huniq : ∀ p : SourcePoint b, project b p = t ↔
      p.2 = mk ∧
      (x = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) p.1.val) 0 = x) ∧
      (y = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) p.1.val) 1 = y) ∧
      (z = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) p.1.val) 2 = z) ∧
      (w = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) p.1.val) 3 = w) := by
    intro ⟨j, m⟩
    have hd (i : Fin 4) : Paths.digitAt b j (4 * b + i.val) < n :=
      Nat.lt_succ_of_le (Paths.bounded b j (4 * b + i.val))
    have hdeq (i : Fin 4) : Paths.digitAt b j (4 * b + i.val) =
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) i.val := by
      simp [Paths.digitAt, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt i.isLt]
    constructor
    · intro h
      have hmask : m = mk := by
        funext i
        have hi := congrArg (fun f => (f i).val) h
        simp only [project, testRank] at hi
        cases hmi : m i <;> simp [hmi, n] at hi
        · simp [mk, ← hi]
        · simp [mk, ← hi, hd i]
      refine ⟨hmask, ?_, ?_, ?_, ?_⟩
      all_goals
        first
        | (have hi := congrArg (fun f => (f 0).val) h; simp only [project, testRank, t] at hi; cases hm0 : m 0 <;> simp [hm0, n, hdeq 0] at hi <;> omega)
        | (have hi := congrArg (fun f => (f 1).val) h; simp only [project, testRank, t] at hi; cases hm1 : m 1 <;> simp [hm1, n, hdeq 1] at hi <;> omega)
        | (have hi := congrArg (fun f => (f 2).val) h; simp only [project, testRank, t] at hi; cases hm2 : m 2 <;> simp [hm2, n, hdeq 2] at hi <;> omega)
        | (have hi := congrArg (fun f => (f 3).val) h; simp only [project, testRank, t] at hi; cases hm3 : m 3 <;> simp [hm3, n, hdeq 3] at hi <;> omega)
    · rintro ⟨rfl, h0, h1, h2, h3⟩
      funext i
      apply Fin.ext
      fin_cases i
      · simp only [project, testRank, mk, t, hdeq 0]; by_cases hxn : x = n <;> simp [hxn, n] <;> omega
      · simp only [project, testRank, mk, t, hdeq 1]; by_cases hyn : y = n <;> simp [hyn, n] <;> omega
      · simp only [project, testRank, mk, t, hdeq 2]; by_cases hzn : z = n <;> simp [hzn, n] <;> omega
      · simp only [project, testRank, mk, t, hdeq 3]; by_cases hwn : w = n <;> simp [hwn, n] <;> omega
  simp_rw [hget]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  -- Collapse mask sum on RHS using `p.2 = mk`
  have hrhs :
      (∑ j : Fin (Paths.radix b), ∑ m : Masks.Mask, if project b (j, m) = t then 1 else 0) =
      ∑ j ∈ range (Paths.radix b),
        if (x = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 0 = x) ∧
           (y = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 1 = y) ∧
           (z = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 2 = z) ∧
           (w = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 3 = w)
        then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [huniq (j, _), ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hrhs]
  -- Swap 4 sums on LHS with `j` and collapse indicators
  have swap4 (S1 S2 S3 S4 : Finset Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat) :
      ∑ a ∈ S1, ∑ c ∈ S2, ∑ d ∈ S3, ∑ e ∈ S4, ∑ j ∈ range (Paths.radix b), F a c d e j =
      ∑ j ∈ range (Paths.radix b), ∑ a ∈ S1, ∑ c ∈ S2, ∑ d ∈ S3, ∑ e ∈ S4, F a c d e j := by
    rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
  rw [swap4]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < Paths.radix b := mem_range.mp hj
  have hd0 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 0 < n :=
    Nat.lt_succ_of_le (word_digit_lt b j hj' 0)
  have hd1 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 1 < n :=
    Nat.lt_succ_of_le (word_digit_lt b j hj' 1)
  have hd2 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 2 < n :=
    Nat.lt_succ_of_le (word_digit_lt b j hj' 2)
  have hd3 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 3 < n :=
    Nat.lt_succ_of_le (word_digit_lt b j hj' 3)
  simp only [ite_and, Finset.sum_ite_eq]
  by_cases hxn : x = n <;> by_cases hyn : y = n <;> by_cases hzn : z = n <;> by_cases hwn : w = n <;>
    simp [hxn, hyn, hzn, hwn, hd0, hd1, hd2, hd3]

theorem fastMass_eq_zero_of_gt (b x y z w : Nat)
    (hx : x < 10) (hy : y < 10) (hz : z < 10) (hw : w < 10)
    (hgt : FastRows.cap b + 1 < x ∨ FastRows.cap b + 1 < y ∨
           FastRows.cap b + 1 < z ∨ FastRows.cap b + 1 < w) :
    FastEnd.fastMass b x y z w = 0 := by
  rw [massLite]
  let t : Projected := ![⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩]
  have ht : ∀ i : Fin 4, projVec t i ≤ 9 := fun i => Nat.le_of_lt_succ (t i).isLt
  have hfm : fastMass b x y z w = projectMass b (projVec t) := by
    have := (projectMassEq b (projVec t) ht).symm
    simpa [t, projVec] using this
  rw [hfm, projectionPrice b t, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  rcases hgt with h | h | h | h
  · have := congrArg (fun f => (f 0).val) hp
    have hb := testBound b p.1 p.2 0
    simp only [project, t] at this; change FastRows.cap b + 1 < x at h; change Paths.cap b + 1 ≥ _ at hb; omega
  · have := congrArg (fun f => (f 1).val) hp
    have hb := testBound b p.1 p.2 1
    simp only [project, t] at this; change FastRows.cap b + 1 < y at h; change Paths.cap b + 1 ≥ _ at hb; omega
  · have := congrArg (fun f => (f 2).val) hp
    have hb := testBound b p.1 p.2 2
    simp only [project, t] at this; change FastRows.cap b + 1 < z at h; change Paths.cap b + 1 ≥ _ at hb; omega
  · have := congrArg (fun f => (f 3).val) hp
    have hb := testBound b p.1 p.2 3
    simp only [project, t] at this; change FastRows.cap b + 1 < w at h; change Paths.cap b + 1 ≥ _ at hb; omega

#print axioms grid_cnt_eq
#print axioms grid_mass_eq
#print axioms fastMass_eq_zero_of_gt

end Uniform2754.LateProduct.Fast.Poly29
