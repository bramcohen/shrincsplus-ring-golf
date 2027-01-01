import Uniform2752LateProductFastDPCore
import LateDirectRate
import LateDirectBankBridge
import Uniform2754LateProductRateSpec
import Alias29FastCDF
import Alias29Chunk
import Alias29FastRowsProof
import Alias29ContactsPairProjectedCode
import Alias29ContactsPairRankLiteEq
import Alias29ContactsPairGatherEval

/-! Soundness of `buildRates04` (`BoxPoly29` `vTable` for `f = 0..4`):
every entry `v` in `buildRates04.getChannel u b i` satisfies
`count u b k d e i r * 2^304 ≤ v * Dot.unit b (k + d)`. -/
namespace Uniform2754.LateProduct.FastDP

open Finset
open Alias29 PairLite
open Uniform2754.LateProduct.Fast
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

/-! ### 1. Polynomial evaluation & uniqueness -/

def evalPoly (R : Int) : Poly → Int
  | [] => 0
  | a :: as => a + R * evalPoly R as

private theorem evalPoly_add (R : Int) : ∀ p q : Poly,
    evalPoly R (addPoly p q) = evalPoly R p + evalPoly R q
  | [], _ => by simp [addPoly, evalPoly]
  | _ :: _, [] => by simp [addPoly, evalPoly]
  | _ :: xs, _ :: ys => by simp only [addPoly, evalPoly, evalPoly_add R xs ys]; ring

private theorem evalPoly_map_neg (R : Int) : ∀ p : Poly,
    evalPoly R (p.map (- ·)) = - evalPoly R p
  | [] => by simp [evalPoly]
  | _ :: xs => by simp only [List.map_cons, evalPoly, evalPoly_map_neg R xs]; ring

private theorem evalPoly_sub (R : Int) : ∀ p q : Poly,
    evalPoly R (subPoly p q) = evalPoly R p - evalPoly R q
  | [], _ => by simp [subPoly, evalPoly, evalPoly_map_neg]
  | _ :: _, [] => by simp [subPoly, evalPoly]
  | _ :: xs, _ :: ys => by simp only [subPoly, evalPoly, evalPoly_sub R xs ys]; ring

private theorem evalPoly_scale (R c : Int) : ∀ p : Poly,
    evalPoly R (scalePoly c p) = c * evalPoly R p
  | [] => by simp [scalePoly, evalPoly]
  | _ :: xs => by simp only [scalePoly, evalPoly, evalPoly_scale R c xs]; ring

private theorem evalPoly_mulLinAux (R c0 c1 : Int) : ∀ (carry : Int) (p : Poly),
    evalPoly R (mulLinAux c0 c1 carry p) = carry + evalPoly R p * (c0 + c1 * R)
  | carry, [] => by unfold mulLinAux; by_cases h : carry = 0 <;> simp [h, evalPoly]
  | carry, x :: xs => by simp only [mulLinAux, evalPoly, evalPoly_mulLinAux R c0 c1 (x * c1) xs]; ring

private theorem evalPoly_mulLin (R c0 c1 : Int) (p : Poly) :
    evalPoly R (mulLin c0 c1 p) = evalPoly R p * (c0 + c1 * R) := by
  unfold mulLin
  by_cases h : c0 == 0 && c1 == 0
  · simp only [h, if_true, evalPoly]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp only [h, if_false, evalPoly_mulLinAux, zero_add]

private theorem evalPoly_mulLinPow (R c0 c1 : Int) : ∀ (n : Nat) (p : Poly),
    evalPoly R (mulLinPow c0 c1 n p) = evalPoly R p * (c0 + c1 * R) ^ n
  | 0, _ => by simp [mulLinPow]
  | n + 1, p => by rw [mulLinPow, evalPoly_mulLinPow R c0 c1 n, evalPoly_mulLin]; ring

private theorem evalPoly_eq_zero_of_eventually : ∀ (p : Poly),
    (∃ M : Nat, ∀ R : Nat, M ≤ R → evalPoly (R : Int) p = 0) →
    ∀ s, p.getD s 0 = 0
  | [], _, _ => by simp
  | a :: as, ⟨M, hM⟩, s => by
    have ha : a = 0 := by
      by_contra hne
      let R := max M (a.natAbs + 1)
      have h0 := hM R (le_max_left _ _)
      simp only [evalPoly] at h0
      have hdvd : (R : Int) ∣ a := ⟨-evalPoly (R : Int) as, by omega⟩
      have hle : R ≤ a.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
        (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
      omega
    have has : ∀ R : Nat, max M 1 ≤ R → evalPoly (R : Int) as = 0 := by
      intro R hR
      have h0 := hM R (le_trans (le_max_left _ _) hR)
      simp only [evalPoly, ha, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by omega)
    cases s with
    | zero => simpa using ha
    | succ s' => exact evalPoly_eq_zero_of_eventually as ⟨max M 1, has⟩ s'

private theorem evalPoly_ofFn (R : Int) : ∀ (n : Nat) (f : Nat → Int),
    evalPoly R (List.ofFn (fun i : Fin n => f i.val)) = ∑ i ∈ range n, f i * R ^ i
  | 0, _ => by simp [evalPoly]
  | n + 1, f => by
    rw [List.ofFn_succ, evalPoly, evalPoly_ofFn R n (fun i => f (i + 1)), sum_range_succ', mul_sum]
    simp only [pow_zero, mul_one, pow_succ', mul_left_comm]
    ring

private theorem poly_coeff_eq_of_eval_eq (p : Poly) (n : Nat) (f : Nat → Int)
    (h : ∀ R : Nat, evalPoly (R : Int) p = ∑ i ∈ range n, f i * (R : Int) ^ i) :
    ∀ s < n, p.getD s 0 = f s := by
  let q := List.ofFn (fun i : Fin n => f i.val)
  have hzero : ∀ R : Nat, 0 ≤ R → evalPoly (R : Int) (subPoly p q) = 0 := fun R _ => by
    rw [evalPoly_sub, h R, evalPoly_ofFn, sub_self]
  intro s hs
  have hgs := evalPoly_eq_zero_of_eventually (subPoly p q) ⟨0, hzero⟩ s
  have hsub : ∀ (xs ys : Poly) (i : Nat), (subPoly xs ys).getD i 0 = xs.getD i 0 - ys.getD i 0 := by
    intro xs; induction xs with
    | nil => intro ys i; induction ys generalizing i with | nil => simp [subPoly] | cons _ _ ih => cases i <;> simp [subPoly, ih]
    | cons _ _ ih => intro ys i; cases ys with | nil => cases i <;> simp [subPoly] | cons _ _ => cases i <;> simp [subPoly, ih]
  rw [hsub] at hgs
  have hq : q.getD s 0 = f s := by simp [q, List.getD_eq_getElem?_getD, hs]
  omega

private theorem getD_addVec (v1 v2 : PolyVec) (k : Nat) (R : Int) :
    evalPoly R ((addVec v1 v2).getD k []) = evalPoly R (v1.getD k []) + evalPoly R (v2.getD k []) := by
  induction v1 generalizing v2 k with
  | nil => simp [addVec, evalPoly]
  | cons _ _ ih => cases v2 with | nil => simp [addVec, evalPoly] | cons _ _ => cases k <;> simp [addVec, evalPoly_add, ih]

private theorem getD_subVec (v1 v2 : PolyVec) (k : Nat) (R : Int) :
    evalPoly R ((subVec v1 v2).getD k []) = evalPoly R (v1.getD k []) - evalPoly R (v2.getD k []) := by
  induction v1 generalizing v2 k with
  | nil => induction v2 generalizing k with | nil => simp [subVec, evalPoly] | cons _ _ ih => cases k <;> simp [subVec, evalPoly, evalPoly_map_neg, ih]
  | cons _ _ ih => cases v2 with | nil => simp [subVec, evalPoly] | cons _ _ => cases k <;> simp [subVec, evalPoly_sub, ih]

private theorem getD_scaleVec (c : Int) (v : PolyVec) (k : Nat) (R : Int) :
    evalPoly R ((scaleVec c v).getD k []) = c * evalPoly R (v.getD k []) := by
  unfold scaleVec; split_ifs with h0 h1
  · simp only [beq_iff_eq] at h0; simp [h0, evalPoly]
  · simp only [beq_iff_eq] at h1; simp [h1]
  · induction v generalizing k with | nil => simp [evalPoly] | cons _ _ ih => cases k <;> simp [evalPoly_scale, ih]

private theorem getD_mulLinVec (c0 c1 : Int) (v : PolyVec) (k : Nat) (R : Int) :
    evalPoly R ((mulLinVec c0 c1 v).getD k []) = evalPoly R (v.getD k []) * (c0 + c1 * R) := by
  unfold mulLinVec; split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2, evalPoly]
  · induction v generalizing k with | nil => simp [evalPoly] | cons _ _ ih => cases k <;> simp [evalPoly_mulLin, ih]

private theorem getD_stepK (c0 c1 : Int) : ∀ (n : Nat) (cur : Poly) (k : Nat) (R : Int),
    k < n → evalPoly R ((stepK c0 c1 n cur).getD k []) = evalPoly R cur * (c0 + c1 * R) ^ k
  | 0, _, _, _, hk => by omega
  | _ + 1, _, 0, _, _ => by simp [stepK]
  | n + 1, cur, k + 1, R, hk => by
    simp only [stepK, List.getD_cons_succ]
    rw [getD_stepK c0 c1 n (mulLin c0 c1 cur) k R (by omega), evalPoly_mulLin]; ring

private theorem getD_take_eq {α : Type} (xs : List α) (n k : Nat) (d : α) (hk : k < n) :
    (xs.take n).getD k d = xs.getD k d := by
  induction xs generalizing n k with
  | nil => simp
  | cons _ _ ih => cases n with | zero => omega | succ n' => cases k with | zero => simp | succ k' => simpa using ih n' k' (by omega)

/-! ### 2. BlockGrid algebraic equivalence -/

private theorem length_listModify {α : Type} : ∀ (xs : List α) (i : Nat) (f : α → α),
    (listModify xs i f).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, f => by simp [listModify, length_listModify xs i f]

private theorem getD_listModify {α : Type} : ∀ (xs : List α) (i j : Nat) (f : α → α) (d : α),
    i < xs.length →
    (listModify xs i f).getD j d = if j = i then f (xs.getD j d) else xs.getD j d
  | [], _, _, _, _, hi => by simp at hi
  | _ :: _, 0, 0, _, _, _ => by simp [listModify]
  | _ :: _, 0, _ + 1, _, _, _ => by simp [listModify]
  | _ :: _, _ + 1, 0, _, _, _ => by simp [listModify]
  | _ :: xs, i + 1, j + 1, f, d, hi => by
    simp only [List.length_cons] at hi
    simpa [listModify] using getD_listModify xs i j f d (by omega)

private theorem getD_addL1 (xs ys : List Nat) (i : Nat) : (addL1 xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp [addL1]
  | cons _ _ ih => cases ys with | nil => simp [addL1] | cons _ _ => cases i <;> simp [addL1, ih]

private theorem getD_addL2 (xs ys : List (List Nat)) (i j : Nat) :
    ((addL2 xs ys).getD i []).getD j 0 = (xs.getD i []).getD j 0 + (ys.getD i []).getD j 0 := by
  induction xs generalizing ys i with
  | nil => simp [addL2]
  | cons _ _ ih => cases ys with | nil => simp [addL2] | cons _ _ => cases i <;> simp [addL2, getD_addL1, ih]

private theorem getD_addL3 (xs ys : List (List (List Nat))) (i j k : Nat) :
    (((addL3 xs ys).getD i []).getD j []).getD k 0 =
      ((xs.getD i []).getD j []).getD k 0 + ((ys.getD i []).getD j []).getD k 0 := by
  induction xs generalizing ys i with
  | nil => simp [addL3]
  | cons _ _ ih => cases ys with | nil => simp [addL3] | cons _ _ => cases i <;> simp [addL3, getD_addL2, ih]

private theorem getD_prefGo_hom {α : Type} (add : α → α → α) (proj : α → Nat) (d : α)
    (hadd : ∀ a b, proj (add a b) = proj a + proj b) :
    ∀ (acc : α) (xs : List α) (i : Nat), i < xs.length →
      proj ((prefGo add acc xs).getD i d) = proj acc + ∑ j ∈ range i, proj (xs.getD j d)
  | _, [], _, hi => by simp at hi
  | _, _ :: _, 0, _ => by simp [prefGo]
  | acc, x :: xs, i + 1, hi => by
    simp only [List.length_cons] at hi
    simp only [prefGo, List.getD_cons_succ]
    rw [getD_prefGo_hom add proj d hadd (add acc x) xs i (by omega), hadd, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]; omega

private theorem foldl_hom {α : Type} (add : α → α → α) (proj : α → Nat) (d : α)
    (hadd : ∀ a b, proj (add a b) = proj a + proj b) :
    ∀ (acc : α) (xs : List α),
      proj (xs.foldl add acc) = proj acc + ∑ j ∈ range xs.length, proj (xs.getD j d)
  | _, [] => by simp
  | acc, x :: xs => by
    simp only [List.foldl_cons, List.length_cons, sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
    rw [foldl_hom add proj d hadd (add acc x) xs, hadd]; omega

private theorem getD_sumToN_hom {α : Type} (add : α → α → α) (z d : α) (proj : α → Nat)
    (hadd : ∀ a b, proj (add a b) = proj a + proj b) (hz : proj z = 0)
    (n : Nat) (xs : List α) (hn : n < xs.length) (i : Nat) :
    proj ((sumToN add z n xs).getD i d) =
      if i = n then ∑ j ∈ range n, proj (xs.getD j d) else proj (xs.getD i d) := by
  unfold sumToN; rw [getD_listModify xs n i _ d hn]
  split_ifs with hi
  · rw [foldl_hom add proj d hadd z (xs.take n), hz, zero_add, List.length_take, Nat.min_eq_left (by omega)]
    exact sum_congr rfl fun j hj => by rw [getD_take_eq xs n j d (mem_range.mp hj)]
  · rfl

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

private theorem listModify_ge {α : Type} : ∀ (xs : List α) (k : Nat) (f : α → α),
    xs.length ≤ k → listModify xs k f = xs
  | [], _, _, _ => rfl
  | _ :: xs, 0, _, hk => by simp at hk
  | _ :: xs, k + 1, f, hk => by simp [listModify, listModify_ge xs k f (by simpa using hk)]

private theorem shape10_inc4 {g : List (List (List (List Nat)))} (hg : shape10 g)
    (a b c d : Nat) : shape10 (inc4 g a b c d) := by
  obtain ⟨h0, h1⟩ := hg
  refine ⟨by simp [inc4, length_listModify, h0], fun x hx => ?_⟩
  by_cases ha : a < 10
  · rw [inc4, getD_listModify g a x _ [] (by omega)]
    split_ifs with hxa
    · subst hxa; obtain ⟨hx1, hx2⟩ := h1 x hx
      refine ⟨by simp [length_listModify, hx1], fun y hy => ?_⟩
      by_cases hb : b < 10
      · rw [getD_listModify _ b y _ [] (by omega)]
        split_ifs with hyb
        · subst hyb; obtain ⟨hy1, hy2⟩ := hx2 y hy
          refine ⟨by simp [length_listModify, hy1], fun z hz => ?_⟩
          by_cases hc : c < 10
          · rw [getD_listModify _ c z _ [] (by omega)]
            split_ifs with hzc
            · subst hzc; simp [length_listModify, hy2 z hz]
            · exact hy2 z hz
          · rw [listModify_ge _ c _ (by omega)]; exact hy2 z hz
        · exact hx2 y hy
      · rw [listModify_ge _ b _ (by omega)]; exact hx2 y hy
    · exact h1 x hx
  · rw [inc4, listModify_ge g a _ (by omega)]; exact h1 x hx

private theorem get4_inc4 {g : List (List (List (List Nat)))} (hg : shape10 g)
    {a b c d : Nat} (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10) (x y z w : Nat) :
    get4 (inc4 g a b c d) x y z w =
      get4 g x y z w + if x = a ∧ y = b ∧ z = c ∧ w = d then 1 else 0 := by
  obtain ⟨h0, h1⟩ := hg; unfold get4 inc4
  rw [getD_listModify g a x _ [] (by omega)]
  split_ifs with hxa
  · subst hxa; obtain ⟨hx1, hx2⟩ := h1 x ha
    rw [getD_listModify _ b y _ [] (by omega)]
    split_ifs with hyb
    · subst hyb; obtain ⟨hy1, hy2⟩ := hx2 y hb
      rw [getD_listModify _ c z _ [] (by omega)]
      split_ifs with hzc
      · subst hzc; rw [getD_listModify _ d w _ 0 (by rw [hy2 z hc]; exact hd)]
        split_ifs with hwd <;> simp [hwd]
      · simp [hzc]
    · simp [hyb]
  · simp [hxa]

private theorem word_digit_lt (b j : Nat) (hj : j < Paths.radix b) (i : Fin 4) :
    Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) i.val ≤ Paths.cap b := by
  have hb := Paths.bounded b ⟨j, hj⟩ (4 * b + i.val)
  simpa [Paths.digitAt, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt i.isLt] using hb

private theorem cap_le_eight (b : Nat) : Paths.cap b ≤ 8 := by unfold Paths.cap; split_ifs <;> decide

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
  | 0, _ => ⟨shape10_zero4, fun _ _ _ _ => by simp [buildHistAux, get4_zero4]⟩
  | m + 1, hm => by
    obtain ⟨hsh, hget⟩ := hist4_spec b m (by omega)
    have hcap := cap_le_eight b
    have h0 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 0 < 10 := Nat.lt_of_le_of_lt (word_digit_lt b m (by omega) 0) (by omega)
    have h1 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 1 < 10 := Nat.lt_of_le_of_lt (word_digit_lt b m (by omega) 1) (by omega)
    have h2 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 2 < 10 := Nat.lt_of_le_of_lt (word_digit_lt b m (by omega) 2) (by omega)
    have h3 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 3 < 10 := Nat.lt_of_le_of_lt (word_digit_lt b m (by omega) 3) (by omega)
    refine ⟨shape10_inc4 hsh _ _ _ _, fun x y z w => ?_⟩
    rw [buildHistAux, get4_inc4 hsh h0 h1 h2 h3 x y z w, hget x y z w, range_add_one, filter_insert]
    by_cases heq :
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 0 = x ∧
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 1 = y ∧
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 2 = z ∧
        Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) m) 3 = w
    · have h1' : x = _ ∧ y = _ ∧ z = _ ∧ w = _ := ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩
      simp [heq, h1', Finset.card_insert_of_not_mem]
    · have h1' : ¬(x = _ ∧ y = _ ∧ z = _ ∧ w = _) := fun h => heq ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
      simp [heq, h1']

private theorem swap4_sum {α : Type} [AddCommMonoid α] (S1 S2 S3 S4 S5 : Finset Nat)
    (F : Nat → Nat → Nat → Nat → Nat → α) :
    ∑ a ∈ S1, ∑ c ∈ S2, ∑ d ∈ S3, ∑ e ∈ S4, ∑ j ∈ S5, F a c d e j =
    ∑ j ∈ S5, ∑ a ∈ S1, ∑ c ∈ S2, ∑ d ∈ S3, ∑ e ∈ S4, F a c d e j := by
  rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

theorem grid_cnt_eq (b x y z w : Nat)
    (hx : x ≤ FastRows.cap b + 1) (hy : y ≤ FastRows.cap b + 1)
    (hz : z ≤ FastRows.cap b + 1) (hw : w ≤ FastRows.cap b + 1) :
    (buildBlockGrid b).getCnt x y z w = FastRows.cnt b x y z w := by
  have hcap := cap_le_eight b
  have hcap_eq : FastRows.cap b = Paths.cap b := rfl
  have hx10 : x < 10 := by omega
  have hy10 : y < 10 := by omega
  have hz10 : z < 10 := by omega
  have hw10 : w < 10 := by omega
  obtain ⟨⟨h0, h1⟩, hget⟩ := hist4_spec b (Paths.radix b) le_rfl
  have hcnt : (buildBlockGrid b).getCnt x y z w =
      ∑ a ∈ range x, ∑ c ∈ range y, ∑ d ∈ range z, ∑ e ∈ range w,
        get4 (buildHistAux (Paths.lookup b) (Paths.radix b)) a c d e := by
    unfold BlockGrid.getCnt buildBlockGrid get4
    change (((pref4 (((buildHistAux (Paths.lookup b) (Paths.radix b)).map fun g1 => g1.map fun g2 => g2.map pref1).map (fun g1 => g1.map pref2) |>.map pref3)).getD x []).getD y []).getD z [] |>.getD w 0 = _
    set h := buildHistAux (Paths.lookup b) (Paths.radix b)
    set c3 := h.map (fun g1 => g1.map (fun g2 => g2.map pref1))
    set c2 := c3.map (fun g1 => g1.map pref2)
    set c1 := c2.map pref3
    have hc1len : c1.length = 10 := by simp [c1, c2, c3, h0]
    have hp4 := getD_prefGo_hom addL3 (fun t => ((t.getD y []).getD z []).getD w 0) [] (fun a b => getD_addL3 a b y z w)
      (List.replicate 10 (List.replicate 10 (List.replicate 10 0))) c1 x (by omega)
    have hrep3 : (((List.replicate 10 (List.replicate 10 (List.replicate 10 0))).getD y []).getD z []).getD w 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hy10, hz10, hw10]
    rw [pref4, hp4, hrep3, zero_add]
    refine sum_congr rfl fun a ha => ?_
    have ha10 : a < 10 := Nat.lt_trans (mem_range.mp ha) hx10
    have hc1a : c1.getD a [] = pref3 (c2.getD a []) := by simp [c1, c2, c3, List.getD_eq_getElem?_getD, h0, ha10]
    rw [hc1a]
    have hc2a_len : (c2.getD a []).length = 10 := by simp [c2, c3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1]
    have hp3 := getD_prefGo_hom addL2 (fun t => (t.getD z []).getD w 0) [] (fun u v => getD_addL2 u v z w)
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
    have hp2 := getD_prefGo_hom addL1 (fun t => t.getD w 0) [] (fun u v => getD_addL1 u v w)
      (List.replicate 10 0) ((c3.getD a []).getD c []) z (by omega)
    have hrep1 : (List.replicate 10 0).getD w 0 = 0 := by simp [List.getD_eq_getElem?_getD, hw10]
    rw [pref2, hp2, hrep1, zero_add]
    refine sum_congr rfl fun d hd => ?_
    have hd10 : d < 10 := Nat.lt_trans (mem_range.mp hd) hz10
    have hc3acd : ((c3.getD a []).getD c []).getD d [] = pref1 (((h.getD a []).getD c []).getD d []) := by
      simp [c3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10, ((h1 a ha10).2 c hc10).1, hd10]
    rw [hc3acd]
    have hh_len : (((h.getD a []).getD c []).getD d []).length = 10 := ((h1 a ha10).2 c hc10).2 d hd10
    simpa [pref1] using getD_prefGo_hom (· + ·) id 0 (fun _ _ => rfl) 0 (((h.getD a []).getD c []).getD d []) w (by omega)
  rw [hcnt, Paths.cntFast]
  let m : Quad := ![x, y, z, w]
  have hm : ∀ i : Fin 4, m i ≤ Paths.cap b + 1 := by intro i; fin_cases i <;> simpa [m, hcap_eq] using ‹_›
  change _ = Paths.cnt b (m 0) (m 1) (m 2) (m 3)
  rw [Paths.cnt_eq b m hm, Paths.exactCount b m hm]
  simp_rw [hget]
  unfold Contacts.admitted
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [swap4_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_range]
  have hcond :
      (Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 0 < x ∧
       Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 1 < y ∧
       Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 2 < z ∧
       Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 3 < w) ↔
      (∀ i : Fin 4, Paths.digitAt b j (4 * b + i.val) < m i) := by
    constructor
    · intro h i; fin_cases i <;> simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using
        (by first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)
    · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;>
        first | (simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using h 0)
              | (simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using h 1)
              | (simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using h 2)
              | (simpa [m, Paths.digitAt, Nat.add_mod, Nat.mul_mod_right] using h 3)
  by_cases h1 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 0 < x <;>
  by_cases h2 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 1 < y <;>
  by_cases h3 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 2 < z <;>
  by_cases h4 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) 3 < w <;>
    simp [h1, h2, h3, h4, ← hcond]

theorem grid_mass_eq (b x y z w : Nat)
    (hx : x ≤ FastRows.cap b + 1) (hy : y ≤ FastRows.cap b + 1)
    (hz : z ≤ FastRows.cap b + 1) (hw : w ≤ FastRows.cap b + 1) :
    (buildBlockGrid b).getMass x y z w = FastEnd.fastMass b x y z w := by
  have hcap := cap_le_eight b
  have hcap_eq : FastRows.cap b = Paths.cap b := rfl
  let n := Paths.cap b + 1
  have hn10 : n < 10 := by omega
  have hx10 : x < 10 := by omega
  have hy10 : y < 10 := by omega
  have hz10 : z < 10 := by omega
  have hw10 : w < 10 := by omega
  obtain ⟨⟨h0, h1⟩, hget⟩ := hist4_spec b (Paths.radix b) le_rfl
  have hmass : (buildBlockGrid b).getMass x y z w =
      ∑ a ∈ (if x = n then range n else {x}),
      ∑ c ∈ (if y = n then range n else {y}),
      ∑ d ∈ (if z = n then range n else {z}),
      ∑ e ∈ (if w = n then range n else {w}),
        get4 (buildHistAux (Paths.lookup b) (Paths.radix b)) a c d e := by
    unfold BlockGrid.getMass buildBlockGrid get4
    change (((sumN4 n (((buildHistAux (Paths.lookup b) (Paths.radix b)).map fun g1 => g1.map fun g2 => g2.map (sumN1 n)).map (fun g1 => g1.map (sumN2 n)) |>.map (sumN3 n))).getD x []).getD y []).getD z [] |>.getD w 0 = _
    set h := buildHistAux (Paths.lookup b) (Paths.radix b)
    set m3 := h.map (fun g1 => g1.map (fun g2 => g2.map (sumN1 n)))
    set m2 := m3.map (fun g1 => g1.map (sumN2 n))
    set m1 := m2.map (sumN3 n)
    have hm1len : m1.length = 10 := by simp [m1, m2, m3, h0]
    have hrep3 : (((List.replicate 10 (List.replicate 10 (List.replicate 10 0))).getD y []).getD z []).getD w 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hy10, hz10, hw10]
    rw [sumN4, getD_sumToN_hom addL3 _ [] (fun t => ((t.getD y []).getD z []).getD w 0) (fun a b => getD_addL3 a b y z w) hrep3 n m1 (by omega) x]
    have step4 : ∀ a < 10,
        (((m1.getD a []).getD y []).getD z []).getD w 0 =
        ∑ c ∈ (if y = n then range n else {y}), ∑ d ∈ (if z = n then range n else {z}),
        ∑ e ∈ (if w = n then range n else {w}), get4 h a c d e := by
      intro a ha10
      have hm1a : m1.getD a [] = sumN3 n (m2.getD a []) := by simp [m1, m2, m3, List.getD_eq_getElem?_getD, h0, ha10]
      rw [hm1a]
      have hm2a_len : (m2.getD a []).length = 10 := by simp [m2, m3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1]
      have hrep2 : ((List.replicate 10 (List.replicate 10 0)).getD z []).getD w 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hz10, hw10]
      rw [sumN3, getD_sumToN_hom addL2 _ [] (fun t => (t.getD z []).getD w 0) (fun u v => getD_addL2 u v z w) hrep2 n (m2.getD a []) (by omega) y]
      have step3 : ∀ c < 10,
          (((m2.getD a []).getD c []).getD z []).getD w 0 =
          ∑ d ∈ (if z = n then range n else {z}), ∑ e ∈ (if w = n then range n else {w}), get4 h a c d e := by
        intro c hc10
        have hm2ac : (m2.getD a []).getD c [] = sumN2 n ((m3.getD a []).getD c []) := by
          simp [m2, m3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10]
        rw [hm2ac]
        have hm3ac_len : ((m3.getD a []).getD c []).length = 10 := by
          simp [m3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10, ((h1 a ha10).2 c hc10).1]
        have hrep1 : (List.replicate 10 0).getD w 0 = 0 := by simp [List.getD_eq_getElem?_getD, hw10]
        rw [sumN2, getD_sumToN_hom addL1 _ [] (fun t => t.getD w 0) (fun u v => getD_addL1 u v w) hrep1 n ((m3.getD a []).getD c []) (by omega) z]
        have step2 : ∀ d < 10, (((m3.getD a []).getD c []).getD d []).getD w 0 =
            ∑ e ∈ (if w = n then range n else {w}), get4 h a c d e := by
          intro d hd10
          have hm3acd : ((m3.getD a []).getD c []).getD d [] = sumN1 n (((h.getD a []).getD c []).getD d []) := by
            simp [m3, List.getD_eq_getElem?_getD, h0, ha10, (h1 a ha10).1, hc10, ((h1 a ha10).2 c hc10).1, hd10]
          rw [hm3acd, sumN1]
          have hh_len : (((h.getD a []).getD c []).getD d []).length = 10 := ((h1 a ha10).2 c hc10).2 d hd10
          have hs1 := getD_sumToN_hom (· + ·) 0 0 id (fun _ _ => rfl) rfl n (((h.getD a []).getD c []).getD d []) (by omega) w
          split_ifs with hwn <;> simpa [hwn, get4] using hs1
        split_ifs with hzn
        · exact sum_congr rfl fun d hd => step2 d (Nat.lt_trans (mem_range.mp hd) hn10)
        · simpa using step2 z hz10
      split_ifs with hyn
      · exact sum_congr rfl fun c hc => step3 c (Nat.lt_trans (mem_range.mp hc) hn10)
      · simpa using step3 y hy10
    split_ifs with hxn
    · exact sum_congr rfl fun a ha => step4 a (Nat.lt_trans (mem_range.mp ha) hn10)
    · simpa using step4 x hx10
  rw [hmass, massLite]
  let t : Projected := ![⟨x, hx10⟩, ⟨y, hy10⟩, ⟨z, hz10⟩, ⟨w, hw10⟩]
  have ht : ∀ i : Fin 4, projVec t i ≤ 9 := fun i => Nat.le_of_lt_succ (t i).isLt
  have hfm : fastMass b x y z w = projectMass b (projVec t) := by
    simpa [t, projVec] using (projectMassEq b (projVec t) ht).symm
  rw [hfm, projectionPrice b t]
  let mk : Masks.Mask := fun i => decide ((t i).val < n)
  have huniq : ∀ p : SourcePoint b, project b p = t ↔
      p.2 = mk ∧
      (x = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) p.1.val) 0 = x) ∧
      (y = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) p.1.val) 1 = y) ∧
      (z = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) p.1.val) 2 = z) ∧
      (w = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) p.1.val) 3 = w) := by
    intro ⟨j, m⟩
    have hd (i : Fin 4) : Paths.digitAt b j (4 * b + i.val) < n := Nat.lt_succ_of_le (Paths.bounded b j (4 * b + i.val))
    have hdeq (i : Fin 4) : Paths.digitAt b j (4 * b + i.val) = Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j.val) i.val := by
      simp [Paths.digitAt, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt i.isLt]
    constructor
    · intro h
      have hmask : m = mk := by
        funext i; have hi := congrArg (fun f => (f i).val) h
        simp only [project, testRank] at hi
        cases hmi : m i <;> simp [hmi, n] at hi
        · simp [mk, ← hi]
        · simp [mk, ← hi, hd i]
      refine ⟨hmask, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (have hi := congrArg (fun f => (f 0).val) h; simp only [project, testRank, t] at hi; cases hm0 : m 0 <;> simp [hm0, n, hdeq 0] at hi <;> omega)
        | (have hi := congrArg (fun f => (f 1).val) h; simp only [project, testRank, t] at hi; cases hm1 : m 1 <;> simp [hm1, n, hdeq 1] at hi <;> omega)
        | (have hi := congrArg (fun f => (f 2).val) h; simp only [project, testRank, t] at hi; cases hm2 : m 2 <;> simp [hm2, n, hdeq 2] at hi <;> omega)
        | (have hi := congrArg (fun f => (f 3).val) h; simp only [project, testRank, t] at hi; cases hm3 : m 3 <;> simp [hm3, n, hdeq 3] at hi <;> omega)
    · rintro ⟨rfl, h0, h1, h2, h3⟩; funext i; apply Fin.ext; fin_cases i
      · simp only [project, testRank, mk, t, hdeq 0]; by_cases hxn : x = n <;> simp [hxn, n] <;> omega
      · simp only [project, testRank, mk, t, hdeq 1]; by_cases hyn : y = n <;> simp [hyn, n] <;> omega
      · simp only [project, testRank, mk, t, hdeq 2]; by_cases hzn : z = n <;> simp [hzn, n] <;> omega
      · simp only [project, testRank, mk, t, hdeq 3]; by_cases hwn : w = n <;> simp [hwn, n] <;> omega
  simp_rw [hget]; simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Fintype.sum_prod_type]
  have hrhs : (∑ j : Fin (Paths.radix b), ∑ m : Masks.Mask, if project b (j, m) = t then 1 else 0) =
      ∑ j ∈ range (Paths.radix b),
        if (x = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 0 = x) ∧
           (y = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 1 = y) ∧
           (z = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 2 = z) ∧
           (w = n ∨ Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 3 = w) then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by simp_rw [huniq (j, _), ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hrhs, swap4_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hd0 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 0 < n := Nat.lt_succ_of_le (word_digit_lt b j hj' 0)
  have hd1 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 1 < n := Nat.lt_succ_of_le (word_digit_lt b j hj' 1)
  have hd2 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 2 < n := Nat.lt_succ_of_le (word_digit_lt b j hj' 2)
  have hd3 : Alias29.Alphabet.digit (Alias29.Alphabet.word (Paths.lookup b) j) 3 < n := Nat.lt_succ_of_le (word_digit_lt b j hj' 3)
  simp only [ite_and, Finset.sum_ite_eq]
  by_cases hxn : x = n <;> by_cases hyn : y = n <;> by_cases hzn : z = n <;> by_cases hwn : w = n <;>
    simp [hxn, hyn, hzn, hwn, hd0, hd1, hd2, hd3]

private theorem fastMass_eq_zero_of_gt (b x y z w : Nat)
    (hx : x < 10) (hy : y < 10) (hz : z < 10) (hw : w < 10)
    (hgt : FastRows.cap b + 1 < x ∨ FastRows.cap b + 1 < y ∨
           FastRows.cap b + 1 < z ∨ FastRows.cap b + 1 < w) :
    FastEnd.fastMass b x y z w = 0 := by
  rw [massLite]
  let t : Projected := ![⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩]
  have hfm : fastMass b x y z w = projectMass b (projVec t) := by
    simpa [t, projVec] using (projectMassEq b (projVec t) (fun i => Nat.le_of_lt_succ (t i).isLt)).symm
  rw [hfm, projectionPrice b t, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  rcases hgt with h | h | h | h
  · have := congrArg (fun f => (f 0).val) hp; have hb := testBound b p.1 p.2 0; simp only [project, t] at this; change Paths.cap b + 1 < x at h; omega
  · have := congrArg (fun f => (f 1).val) hp; have hb := testBound b p.1 p.2 1; simp only [project, t] at this; change Paths.cap b + 1 < y at h; omega
  · have := congrArg (fun f => (f 2).val) hp; have hb := testBound b p.1 p.2 2; simp only [project, t] at this; change Paths.cap b + 1 < z at h; omega
  · have := congrArg (fun f => (f 3).val) hp; have hb := testBound b p.1 p.2 3; simp only [project, t] at this; change Paths.cap b + 1 < w at h; omega

/-! ### 3. Connecting `buildChannelV` and `buildRates04` to `count u b k d e i r` -/

private theorem evalPoly_resOp (R : Nat) (m lo : Bool) (b : Nat) (p0 p1 : Int) (P : Nat) (p : Poly)
    (hP : p0 + p1 * (R : Int) = (P : Int)) :
    evalPoly (R : Int) (resOp m lo (gridRadix b) p0 p1 p) =
      evalPoly (R : Int) p * (PairLite.reserve m lo b P : Int) := by
  have hr : gridRadix b = FastRows.radix b := rfl
  cases m <;> cases lo
  · simp [resOp, PairLite.reserve, evalPoly_scale]; ring
  · simp [resOp, PairLite.reserve, evalPoly_scale]; ring
  · simp only [resOp, PairLite.reserve, hr, if_true, if_false, evalPoly_mulLin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have hmul : (128 * (FastRows.radix b : Int) * (16 * (FastRows.radix b : Int) + p0) +
        128 * (FastRows.radix b : Int) * p1 * (R : Int)) =
        128 * (FastRows.radix b : Int) * (16 * (FastRows.radix b : Int) + (P : Int)) := by rw [← hP]; ring
    rw [hmul]
  · simp [resOp, PairLite.reserve, evalPoly]

private theorem evalPoly_resOpVec (R : Nat) (m lo : Bool) (b : Nat) (p0 p1 : Int) (P : Nat)
    (v : PolyVec) (k : Nat) (hP : p0 + p1 * (R : Int) = (P : Int)) :
    evalPoly (R : Int) ((resOpVec m lo (gridRadix b) p0 p1 v).getD k []) =
      evalPoly (R : Int) (v.getD k []) * (PairLite.reserve m lo b P : Int) := by
  have hr : gridRadix b = FastRows.radix b := rfl
  cases m <;> cases lo
  · simp [resOpVec, PairLite.reserve, getD_scaleVec]; ring
  · simp [resOpVec, PairLite.reserve, getD_scaleVec]; ring
  · simp only [resOpVec, PairLite.reserve, hr, if_true, if_false, getD_mulLinVec, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have hmul : (128 * (FastRows.radix b : Int) * (16 * (FastRows.radix b : Int) + p0) +
        128 * (FastRows.radix b : Int) * p1 * (R : Int)) =
        128 * (FastRows.radix b : Int) * (16 * (FastRows.radix b : Int) + (P : Int)) := by rw [← hP]; ring
    rw [hmul]
  · simp [resOpVec, PairLite.reserve, evalPoly]

private def mask4 (a0 a1 a2 a3 : Bool) : Masks.Mask :=
  fun j => if j.val = 0 then a0 else if j.val = 1 then a1 else if j.val = 2 then a2 else a3

private theorem natCode_eq_calcSum (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (i a c r o : Bool) :
    (natCode u b k n (fromBits (mask4 i a c r)) v (fromBits (mask4 a c r o)) R : Int) =
      PairLite.calcSum u b k n v R (mask4 i a c r) (mask4 a c r o) := by
  rw [natLift, rankEvalEq, sumLite]; simp [fromBits]

private theorem total_eq_sum (f : Nat → Int) (m : Nat) : FastRows.total f m = ∑ j ∈ range m, f j := by
  induction m with | zero => simp [FastRows.total] | succ m ih => rw [FastRows.total, ih, sum_range_succ]

private theorem pairLite_calcSum_expand (u b k e l : Nat) (v : Bool) (R : Nat) (i a c r o : Bool) :
    PairLite.calcSum u b k (lanes e l) v R (mask4 i a c r) (mask4 a c r o) =
      let m := mask4 i a c r
      let s := starts u b
      let dl := roleCount m true
      let de := roleCount m false
      ((fall l dl * fall e de : Nat) : Int) *
      ∑ z ∈ range (FastRows.cap b + 2), ∑ w ∈ range (FastRows.cap b + 2),
        signAxis r (decide (z ≤ FastRows.cap b)) * signAxis o (decide (w ≤ FastRows.cap b)) *
        ((reserve c (decide (2 < s)) b (offer2 b v R 0 0 z w) *
          reserve r (decide (3 < s)) b (offer3 b v R 0 0 z w) *
          (factorAt (decide (2 < s)) (offer2 b v R 0 0 z w) +
           factorAt (decide (3 < s)) (offer3 b v R 0 0 z w)) ^ (l - dl) : Nat) : Int) *
        ∑ x ∈ range (FastRows.cap b + 2), ∑ y ∈ range (FastRows.cap b + 2),
          let fm := FastEnd.fastMass b x y z w
          if fm = 0 then 0 else
          signAxis a (decide (x ≤ FastRows.cap b)) * signAxis c (decide (y ≤ FastRows.cap b)) *
          ((fm * (reserve i (decide (0 < s)) b (offer0 b v R x y z w) *
                  reserve a (decide (1 < s)) b (offer1 b v R x y z w)) *
            (factorAt (decide (0 < s)) (offer0 b v R x y z w) +
             factorAt (decide (1 < s)) (offer1 b v R x y z w)) ^ (e - de) *
            (center b R x y z w) ^ k : Nat) : Int) := by
  have hcap : FastRows.cap b + 2 ≤ 10 := by change Paths.cap b + 2 ≤ 10; have := cap_le_eight b; omega
  have hpow (n p : Nat) : PairLite.power n p = p ^ n := by unfold PairLite.power; split_ifs with h <;> simp [h]
  have hoff2 (x y z w : Nat) : offer2 b v R x y z w = offer2 b v R 0 0 z w := rfl
  have hoff3 (x y z w : Nat) : offer3 b v R x y z w = offer3 b v R 0 0 z w := rfl
  unfold PairLite.calcSum PairLite.totalCost; simp only [total_eq_sum]
  have restrict (G : Nat → Nat → Nat → Nat → Int)
      (hzero : ∀ x < 10, ∀ y < 10, ∀ z < 10, ∀ w < 10,
        (FastRows.cap b + 1 < x ∨ FastRows.cap b + 1 < y ∨ FastRows.cap b + 1 < z ∨ FastRows.cap b + 1 < w) → G x y z w = 0) :
      ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 10, ∑ w ∈ range 10, G x y z w =
      ∑ z ∈ range (FastRows.cap b + 2), ∑ w ∈ range (FastRows.cap b + 2),
      ∑ x ∈ range (FastRows.cap b + 2), ∑ y ∈ range (FastRows.cap b + 2), G x y z w := by
    have cut1 (f : Nat → Int) (hf : ∀ j < 10, FastRows.cap b + 1 < j → f j = 0) :
        ∑ j ∈ range 10, f j = ∑ j ∈ range (FastRows.cap b + 2), f j := by
      symm; exact sum_subset (range_mono hcap) fun j hj hnot => hf j (mem_range.mp hj) (by simp only [mem_range] at hnot; omega)
    rw [cut1 _ (fun x hx hgx => sum_eq_zero fun y hy => sum_eq_zero fun z hz => sum_eq_zero fun w hw =>
      hzero x hx y (mem_range.mp hy) z (mem_range.mp hz) w (mem_range.mp hw) (Or.inl hgx))]
    trans ∑ x ∈ range (FastRows.cap b + 2), ∑ y ∈ range (FastRows.cap b + 2),
          ∑ z ∈ range (FastRows.cap b + 2), ∑ w ∈ range (FastRows.cap b + 2), G x y z w
    · refine sum_congr rfl fun x hx => ?_
      rw [cut1 _ (fun y hy hgy => sum_eq_zero fun z hz => sum_eq_zero fun w hw =>
        hzero x (lt_of_lt_of_le (mem_range.mp hx) hcap) y hy z (mem_range.mp hz) w (mem_range.mp hw) (Or.inr (Or.inl hgy)))]
      refine sum_congr rfl fun y hy => ?_
      rw [cut1 _ (fun z hz hgz => sum_eq_zero fun w hw =>
        hzero x (lt_of_lt_of_le (mem_range.mp hx) hcap) y (lt_of_lt_of_le (mem_range.mp hy) hcap) z hz w (mem_range.mp hw) (Or.inr (Or.inr (Or.inl hgz))))]
      exact sum_congr rfl fun z hz => cut1 _ (fun w hw hgw =>
        hzero x (lt_of_lt_of_le (mem_range.mp hx) hcap) y (lt_of_lt_of_le (mem_range.mp hy) hcap) z (lt_of_lt_of_le (mem_range.mp hz) hcap) w hw (Or.inr (Or.inr (Or.inr hgw))))
    · rw [Finset.sum_comm]; conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext z; rw [Finset.sum_comm]; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
  rw [restrict _ (fun x hx y hy z hz w hw hgt => by simp [fastMass_eq_zero_of_gt b x y z w hx hy hz hw hgt])]
  simp only [mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hfm : FastEnd.fastMass b x y z w = 0
  · simp [hfm]
  · simp only [hfm, if_false, PairLite.calcOrient, PairLite.calcTerm, mask4, lanes, hpow, hoff2, hoff3, Nat.cast_mul]
    split_ifs with ho
    · simp [ho]
    · ring

private theorem channelEval_expand (u b k e l : Nat) (inc o : Bool) (R : Nat) :
    (channelEval u b k (lanes e l) inc o 0 R : Int) =
      (if inc then 0 else 4 * PairLite.calcSum u b k (lanes e l) true R (mask4 false false false false) (mask4 false false false o)) ∧
    (channelEval u b k (lanes e l) inc o 1 R : Int) + (channelEval u b k (lanes e l) inc o 2 R : Int) =
      (if inc then 0
       else 2 * (PairLite.calcSum u b k (lanes e l) false R (mask4 false false false false) (mask4 false false false o) -
                 PairLite.calcSum u b k (lanes e l) true R (mask4 false false false false) (mask4 false false false o))) +
      ∑ a : Bool, ∑ c : Bool, ∑ r : Bool,
        if inc || a || c || r then PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c r) (mask4 a c r o) else 0 := by
  have hsum (tag : Fin 3) :
      channelEval u b k (lanes e l) inc o tag R =
      ∑ a : Bool, ∑ c : Bool, ∑ r : Bool,
        lineItem (fromBits (mask4 inc a c r))
          (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) false (fromBits (mask4 a c r o)) R)
          (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) true (fromBits (mask4 a c r o)) R) tag := by
    unfold channelEval; rw [← Equiv.sum_comp masksEquiv.symm]
    have hpend (d : Masks.Mask) : pending (fromBits d) = d 3 := by simp [pending, fromBits, masksEquiv]
    have hneed (d : Masks.Mask) : needMask inc (fromBits d) = fromBits (mask4 inc (d 0) (d 1) (d 2)) := by
      ext j; fin_cases j <;> simp [needMask, fromBits, masksEquiv, mask4]
    let e4 : (Bool × Bool × Bool × Bool) ≃ Masks.Mask :=
      { toFun := fun ⟨a, c, r, o'⟩ => mask4 a c r o', invFun := fun d => (d 0, d 1, d 2, d 3),
        left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun d => by funext j; fin_cases j <;> rfl }
    have hbi : (∑ d : Masks.Mask,
        if pending (fromBits d) = o then
          lineItem (needMask inc (fromBits d))
            (natCode u b k (lanes e l) (needMask inc (fromBits d)) false (fromBits d) R)
            (natCode u b k (lanes e l) (needMask inc (fromBits d)) true (fromBits d) R) tag else 0) =
      ∑ a : Bool, ∑ c : Bool, ∑ r : Bool, ∑ o' : Bool,
        if o' = o then
          lineItem (fromBits (mask4 inc a c r))
            (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) false (fromBits (mask4 a c r o')) R)
            (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) true (fromBits (mask4 a c r o')) R) tag else 0 := by
      rw [← Equiv.sum_comp e4]; simp only [Fintype.sum_prod_type, e4, hpend, hneed]
      refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun r _ => sum_congr rfl fun o' _ => ?_
      have hm : mask4 a c r o' 0 = a ∧ mask4 a c r o' 1 = c ∧ mask4 a c r o' 2 = r ∧ mask4 a c r o' 3 = o' := ⟨rfl, rfl, rfl, rfl⟩
      simp [hm]
    change (∑ d : Masks.Mask, _) = _; rw [hbi]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [Finset.sum_ite_eq']
  have hcast (a c r : Bool) (tag : Fin 3) :
      (lineItem (fromBits (mask4 inc a c r))
        (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) false (fromBits (mask4 a c r o)) R)
        (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) true (fromBits (mask4 a c r o)) R) tag : Int) =
      if inc || a || c || r then
        if tag.val = 2 then PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c r) (mask4 a c r o) else 0
      else if tag.val = 0 then 4 * PairLite.calcSum u b k (lanes e l) true R (mask4 inc a c r) (mask4 a c r o)
      else if tag.val = 1 then
        2 * (PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c r) (mask4 a c r o) -
             PairLite.calcSum u b k (lanes e l) true R (mask4 inc a c r) (mask4 a c r o))
      else 0 := by
    rw [simpleLineEq]; unfold simpleLine
    have hthin := thinCode u b k (lanes e l) R (fromBits (mask4 inc a c r)) (fromBits (mask4 a c r o))
    have hm : mask4 inc a c r 0 = inc ∧ mask4 inc a c r 1 = a ∧ mask4 inc a c r 2 = c ∧ mask4 inc a c r 3 = r := ⟨rfl, rfl, rfl, rfl⟩
    simp only [hm]
    by_cases hne : (inc || a || c || r) = true
    · simp only [hne, if_true]; fin_cases tag <;> simp [natCode_eq_calcSum]
    · simp only [hne, Bool.false_eq_true, if_false]; fin_cases tag
      · simp [natCode_eq_calcSum]
      · simp [Nat.cast_sub hthin, natCode_eq_calcSum]
      · simp
  constructor
  · rw [hsum 0, Nat.cast_sum]; simp_rw [Nat.cast_sum, hcast]; cases inc <;> simp [Fintype.sum_bool]
  · rw [hsum 1, hsum 2, Nat.cast_sum, Nat.cast_sum]; simp_rw [Nat.cast_sum, hcast]; cases inc <;> simp [Fintype.sum_bool] <;> ring

private def innerSpec (u b e k : Nat) (v inc a_m1 c_m2 : Bool) (R : Nat) (z w : Nat) : Int :=
  let s := starts u b
  let de := (if inc then 2 else 0) + (if a_m1 then 2 else 0)
  ∑ x ∈ range (FastRows.cap b + 2), ∑ y ∈ range (FastRows.cap b + 2),
    let fm := FastEnd.fastMass b x y z w
    if fm = 0 then 0 else
    signAxis a_m1 (decide (x ≤ FastRows.cap b)) * signAxis c_m2 (decide (y ≤ FastRows.cap b)) *
    ((fm * (reserve inc (decide (0 < s)) b (offer0 b v R x y z w) *
            reserve a_m1 (decide (1 < s)) b (offer1 b v R x y z w)) *
      (factorAt (decide (0 < s)) (offer0 b v R x y z w) +
       factorAt (decide (1 < s)) (offer1 b v R x y z w)) ^ (e - de) *
      (center b R x y z w) ^ k : Nat) : Int)

private theorem outerZW_spec (u b : Nat) (v inc : Bool) :
    ∀ oz ∈ buildOuterZW (buildBlockGrid b) u b v inc,
      oz.z ≤ FastRows.cap b + 1 ∧ oz.w ≤ FastRows.cap b + 1 ∧
      oz.sz = decide (oz.z ≤ FastRows.cap b) ∧ oz.sw = decide (oz.w ≤ FastRows.cap b) ∧
      (∀ R : Nat, oz.p2_0 + oz.p2_1 * (R : Int) = (offer2 b v R 0 0 oz.z oz.w : Int)) ∧
      (∀ R : Nat, oz.q3_0 + oz.q3_1 * (R : Int) = (offer3 b v R 0 0 oz.z oz.w : Int)) ∧
      (∀ R : Nat, oz.hi0 + oz.hi1 * (R : Int) =
        ((factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 oz.z oz.w) +
          factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 oz.z oz.w) : Nat) : Int)) := by
  intro oz hoz; unfold buildOuterZW at hoz
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hoz
  rcases hoz with ⟨z, hz, w, hw, hsome⟩
  split_ifs at hsome with hemp
  · cases hsome
  · injection hsome with hoz_eq; subst hoz_eq
    have hz' : z ≤ FastRows.cap b + 1 := by omega
    have hw' : w ≤ FastRows.cap b + 1 := by omega
    have hnn := grid_cnt_eq b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) le_rfl le_rfl le_rfl le_rfl
    have hzn := grid_cnt_eq b (FastRows.cap b + 1) (FastRows.cap b + 1) z (FastRows.cap b + 1) le_rfl le_rfl hz' le_rfl
    have hnw := grid_cnt_eq b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) w le_rfl le_rfl le_rfl hw'
    have hst : gridStarts u b = starts u b := rfl
    have hcap : (buildBlockGrid b).cap = FastRows.cap b := rfl
    have hrad : (buildBlockGrid b).radix = FastRows.radix b := rfl
    refine ⟨hz', hw', rfl, rfl, ?_, ?_, ?_⟩
    · intro R; simp only [offer2, hcap, hrad, hnn, hzn, hnw]; split_ifs <;> push_cast <;> ring
    · intro R; simp only [offer3, hcap, hrad, hnn, hnw]; split_ifs <;> push_cast <;> ring
    · intro R; simp only [factorAt, offer2, offer3, hst, hcap, hrad, hnn, hzn, hnw]; split_ifs <;> push_cast <;> ring

private theorem computeInnerPair_eval (u b e : Nat) (v inc a_m1 c_m2 : Bool)
    (he : e ≤ 28) (oz : OuterZW) (hoz : oz ∈ buildOuterZW (buildBlockGrid b) u b v inc)
    (k : Nat) (hk : k ≤ 28 - e) (R : Nat) :
    let de := (if inc then 2 else 0) + (if a_m1 then 2 else 0)
    let pair := computeInnerPair oz (28 - e) (e - de) a_m1
    evalPoly (R : Int) ((if c_m2 then pair.1 else pair.2).getD k []) =
      innerSpec u b e k v inc a_m1 c_m2 R oz.z oz.w := by
  intro de pair
  obtain ⟨hz', hw', _, _, _, _, _⟩ := outerZW_spec u b v inc oz hoz
  unfold buildOuterZW at hoz
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hoz
  rcases hoz with ⟨z, hz, w, hw, hsome⟩
  split_ifs at hsome with hemp
  · cases hsome
  injection hsome with hoz_eq
  have hfold : ∀ (pts : List InnerPt) (a00 a01 a10 a11 : PolyVec),
      let res := pts.foldl (fun (q00, q01, q10, q11) pt =>
        let ra := if a_m1 then pt.raT else pt.raF
        if ra.isEmpty then (q00, q01, q10, q11)
        else
          let bp := mulLinPow pt.lo0 pt.lo1 (e - de) ra
          let rows := stepK pt.ctr0 pt.ctr1 (28 - e + 1) bp
          if pt.sx then if pt.sy then (q00, q01, q10, addVec q11 rows) else (q00, q01, addVec q10 rows, q11)
          else if pt.sy then (q00, addVec q01 rows, q10, q11) else (addVec q00 rows, q01, q10, q11)) (a00, a01, a10, a11)
      (evalPoly (R : Int) (res.1.getD k []) = evalPoly (R : Int) (a00.getD k []) +
        (pts.map fun pt => if !pt.sx && !pt.sy then evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum) ∧
      (evalPoly (R : Int) (res.2.1.getD k []) = evalPoly (R : Int) (a01.getD k []) +
        (pts.map fun pt => if !pt.sx && pt.sy then evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum) ∧
      (evalPoly (R : Int) (res.2.2.1.getD k []) = evalPoly (R : Int) (a10.getD k []) +
        (pts.map fun pt => if pt.sx && !pt.sy then evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum) ∧
      (evalPoly (R : Int) (res.2.2.2.getD k []) = evalPoly (R : Int) (a11.getD k []) +
        (pts.map fun pt => if pt.sx && pt.sy then evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum) := by
    intro pts; induction pts with
    | nil => intros; simp
    | cons pt pts ih =>
      intro a00 a01 a10 a11; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hra : (if a_m1 then pt.raT else pt.raF).isEmpty = true
      · have hemp_ra := List.isEmpty_iff.mp hra
        simp only [hra, if_true, hemp_ra, evalPoly, zero_mul, ite_self, zero_add]; exact ih a00 a01 a10 a11
      · simp only [hra, Bool.false_eq_true, if_false]
        have hrow := getD_stepK pt.ctr0 pt.ctr1 (28 - e + 1) (mulLinPow pt.lo0 pt.lo1 (e - de) (if a_m1 then pt.raT else pt.raF)) k R (by omega)
        rw [evalPoly_mulLinPow] at hrow
        cases hsx : pt.sx <;> cases hsy : pt.sy <;>
          simp only [if_true, if_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, zero_add]
        · obtain ⟨h00, h01, h10, h11⟩ := ih (addVec a00 _) a01 a10 a11; exact ⟨by rw [h00, getD_addVec, hrow]; ring, h01, h10, h11⟩
        · obtain ⟨h00, h01, h10, h11⟩ := ih a00 (addVec a01 _) a10 a11; exact ⟨h00, by rw [h01, getD_addVec, hrow]; ring, h10, h11⟩
        · obtain ⟨h00, h01, h10, h11⟩ := ih a00 a01 (addVec a10 _) a11; exact ⟨h00, h01, by rw [h10, getD_addVec, hrow]; ring, h11⟩
        · obtain ⟨h00, h01, h10, h11⟩ := ih a00 a01 a10 (addVec a11 _); exact ⟨h00, h01, h10, by rw [h11, getD_addVec, hrow]; ring⟩
  obtain ⟨h00, h01, h10, h11⟩ := hfold oz.pts [] [] [] []
  simp only [evalPoly, zero_add] at h00 h01 h10 h11
  have hcomb : evalPoly (R : Int) ((if c_m2 then pair.1 else pair.2).getD k []) =
      (oz.pts.map fun pt => signAxis a_m1 pt.sx * signAxis c_m2 pt.sy *
        (evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k)).sum := by
    have hlin (f00 f01 f10 f11 : Int) :
        f00 * (oz.pts.map fun pt => if !pt.sx && !pt.sy then evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum +
        f01 * (oz.pts.map fun pt => if !pt.sx && pt.sy then evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum +
        f10 * (oz.pts.map fun pt => if pt.sx && !pt.sy then evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum +
        f11 * (oz.pts.map fun pt => if pt.sx && pt.sy then evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum =
        (oz.pts.map fun pt => (if pt.sx then (if pt.sy then f11 else f10) else (if pt.sy then f01 else f00)) *
          (evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k)).sum := by
      induction oz.pts with
      | nil => simp
      | cons pt pts ih =>
        simp only [List.map_cons, List.sum_cons]
        cases pt.sx <;> cases pt.sy <;> simp only [if_true, if_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, zero_add] <;> linarith
    cases c_m2 <;> cases a_m1
    · simp only [pair, computeInnerPair, if_false, getD_subVec, h00, h01, h10, h11]
      have h1 := hlin 1 (-1) (-1) 1
      have h2 : ∀ pt : InnerPt, (if pt.sx then (if pt.sy then (1 : Int) else -1) else (if pt.sy then -1 else 1)) = signAxis false pt.sx * signAxis false pt.sy := fun pt => by cases pt.sx <;> cases pt.sy <;> rfl
      simp_rw [h2] at h1; linarith
    · simp only [pair, computeInnerPair, if_true, if_false, getD_subVec, h10, h11]
      have h1 := hlin 0 0 1 (-1)
      have h2 : ∀ pt : InnerPt, (if pt.sx then (if pt.sy then (-1 : Int) else 1) else (if pt.sy then 0 else 0)) = signAxis true pt.sx * signAxis false pt.sy := fun pt => by cases pt.sx <;> cases pt.sy <;> rfl
      simp_rw [h2] at h1; linarith
    · simp only [pair, computeInnerPair, if_true, if_false, getD_subVec, h01, h11]
      have h1 := hlin 0 1 0 (-1)
      have h2 : ∀ pt : InnerPt, (if pt.sx then (if pt.sy then (-1 : Int) else 0) else (if pt.sy then 1 else 0)) = signAxis false pt.sx * signAxis true pt.sy := fun pt => by cases pt.sx <;> cases pt.sy <;> rfl
      simp_rw [h2] at h1; linarith
    · simp only [pair, computeInnerPair, if_true, h11]
      have h1 := hlin 0 0 0 1
      have h2 : ∀ pt : InnerPt, (if pt.sx then (if pt.sy then (1 : Int) else 0) else (if pt.sy then 0 else 0)) = signAxis true pt.sx * signAxis true pt.sy := fun pt => by cases pt.sx <;> cases pt.sy <;> rfl
      simp_rw [h2] at h1; linarith
  rw [hcomb, ← hoz_eq]
  have hmap_sum (n : Nat) (F : Nat → Option InnerPt) (G : InnerPt → Int) :
      ((List.range n).filterMap F |>.map G).sum = ∑ j ∈ range n, match F j with | none => 0 | some pt => G pt := by
    induction n with | zero => simp | succ n ih => rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih, sum_range_succ]; cases F n <;> simp
  have hflat_sum (n : Nat) (F : Nat → List InnerPt) (G : InnerPt → Int) :
      ((List.range n).flatMap F |>.map G).sum = ∑ j ∈ range n, ((F j).map G).sum := by
    induction n with | zero => simp | succ n ih => rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [hflat_sum]; unfold innerSpec
  refine sum_congr rfl fun x hx => ?_; rw [hmap_sum]; refine sum_congr rfl fun y hy => ?_
  have hx' := Nat.le_of_lt_succ (mem_range.mp hx); have hy' := Nat.le_of_lt_succ (mem_range.mp hy)
  have hm := grid_mass_eq b x y z w hx' hy' hz' hw'
  by_cases hfm : FastEnd.fastMass b x y z w = 0
  · simp [hm, hfm]
  · simp only [hm, hfm, beq_iff_eq, if_false]
    have hnn := grid_cnt_eq b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) le_rfl le_rfl le_rfl le_rfl
    have hxn := grid_cnt_eq b x (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) hx' le_rfl le_rfl le_rfl
    have hyn := grid_cnt_eq b (FastRows.cap b + 1) y (FastRows.cap b + 1) (FastRows.cap b + 1) le_rfl hy' le_rfl le_rfl
    have hyz := grid_cnt_eq b (FastRows.cap b + 1) y z (FastRows.cap b + 1) le_rfl hy' hz' le_rfl
    have hyzw := grid_cnt_eq b (FastRows.cap b + 1) y z w le_rfl hy' hz' hw'
    have hnz := grid_cnt_eq b (FastRows.cap b + 1) (FastRows.cap b + 1) z (FastRows.cap b + 1) le_rfl le_rfl hz' le_rfl
    have hnzw := grid_cnt_eq b (FastRows.cap b + 1) (FastRows.cap b + 1) z w le_rfl le_rfl hz' hw'
    have hxy := grid_cnt_eq b x y (FastRows.cap b + 1) (FastRows.cap b + 1) hx' hy' le_rfl le_rfl
    have hxyz := grid_cnt_eq b x y z (FastRows.cap b + 1) hx' hy' hz' le_rfl
    have hxyzw := grid_cnt_eq b x y z w hx' hy' hz' hw'
    have hst : gridStarts u b = starts u b := rfl
    have hp0 : ((if FastRows.cap b + 1 ≤ x then 16 * (FastRows.radix b : Int) else 0) +
         (if v then 0 else 32 * (FastRows.cnt b x (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int)) +
         (if FastRows.cap b + 1 ≤ y then 8 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ z then 4 * (FastRows.cnt b (FastRows.cap b + 1) y (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ w then 2 * (FastRows.cnt b (FastRows.cap b + 1) y z (FastRows.cap b + 1) : Int) else 0)) +
        (2 * (FastRows.cnt b (FastRows.cap b + 1) y z w : Int)) * (R : Int) = (offer0 b v R x y z w : Int) := by
      simp only [offer0]; split_ifs <;> push_cast <;> ring
    have hq1 : ((if FastRows.cap b + 1 ≤ y then 16 * (FastRows.radix b : Int) else 0) +
         (if v then 0 else 32 * (FastRows.cnt b (FastRows.cap b + 1) y (FastRows.cap b + 1) (FastRows.cap b + 1) : Int)) +
         (if FastRows.cap b + 1 ≤ z then 8 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ w then 4 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) z (FastRows.cap b + 1) : Int) else 0)) +
        (4 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) z w : Int)) * (R : Int) = (offer1 b v R x y z w : Int) := by
      simp only [offer1]; split_ifs <;> push_cast <;> ring
    have hctr : ((if FastRows.cap b + 1 ≤ x then 8 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ y then 4 * (FastRows.cnt b x (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ z then 2 * (FastRows.cnt b x y (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ w then (FastRows.cnt b x y z (FastRows.cap b + 1) : Int) else 0)) +
        (FastRows.cnt b x y z w : Int) * (R : Int) = (center b R x y z w : Int) := by
      simp only [center]; split_ifs <;> push_cast <;> ring
    have hlo : ((if 0 < starts u b then (0 : Int) else
          (if FastRows.cap b + 1 ≤ x then 16 * (FastRows.radix b : Int) else 0) +
          (if v then 0 else 32 * (FastRows.cnt b x (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int)) +
          (if FastRows.cap b + 1 ≤ y then 8 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
          (if FastRows.cap b + 1 ≤ z then 4 * (FastRows.cnt b (FastRows.cap b + 1) y (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
          (if FastRows.cap b + 1 ≤ w then 2 * (FastRows.cnt b (FastRows.cap b + 1) y z (FastRows.cap b + 1) : Int) else 0)) +
         (if 1 < starts u b then (0 : Int) else
          (if FastRows.cap b + 1 ≤ y then 16 * (FastRows.radix b : Int) else 0) +
          (if v then 0 else 32 * (FastRows.cnt b (FastRows.cap b + 1) y (FastRows.cap b + 1) (FastRows.cap b + 1) : Int)) +
          (if FastRows.cap b + 1 ≤ z then 8 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
          (if FastRows.cap b + 1 ≤ w then 4 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) z (FastRows.cap b + 1) : Int) else 0))) +
        ((if 0 < starts u b then (0 : Int) else 2 * (FastRows.cnt b (FastRows.cap b + 1) y z w : Int)) +
         (if 1 < starts u b then (0 : Int) else 4 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) z w : Int))) * (R : Int) =
        ((factorAt (decide (0 < starts u b)) (offer0 b v R x y z w) +
          factorAt (decide (1 < starts u b)) (offer1 b v R x y z w) : Nat) : Int) := by
      simp only [factorAt, offer0, offer1]; split_ifs <;> push_cast <;> ring
    have hra_eq :
        evalPoly (R : Int) (if a_m1 then
          resOp true (decide (1 < gridStarts u b)) (gridRadix b) _ _ (resOp inc (decide (0 < gridStarts u b)) (gridRadix b) _ _ [(FastEnd.fastMass b x y z w : Int)])
        else
          resOp false (decide (1 < gridStarts u b)) (gridRadix b) _ _ (resOp inc (decide (0 < gridStarts u b)) (gridRadix b) _ _ [(FastEnd.fastMass b x y z w : Int)])) =
        (FastEnd.fastMass b x y z w : Int) * (reserve inc (decide (0 < starts u b)) b (offer0 b v R x y z w) : Int) *
          (reserve a_m1 (decide (1 < starts u b)) b (offer1 b v R x y z w) : Int) := by
      cases a_m1 <;> simp only [if_true, if_false, hst] <;>
        rw [evalPoly_resOp R _ _ b _ _ _ _ hq1, evalPoly_resOp R _ _ b _ _ _ _ hp0] <;> simp [evalPoly]
    simp only [hnn, hxn, hyn, hyz, hyzw, hnz, hnzw, hxy, hxyz, hxyzw, hst]
    rw [hra_eq, hlo, hctr]; push_cast; ring

private def gatherNoFall (u b e uh k : Nat) (v inc a_m1 c_m2 r_m3 o : Bool) (R : Nat) : Int :=
  let s := starts u b
  ∑ z ∈ range (FastRows.cap b + 2), ∑ w ∈ range (FastRows.cap b + 2),
    signAxis r_m3 (decide (z ≤ FastRows.cap b)) * signAxis o (decide (w ≤ FastRows.cap b)) *
    ((reserve c_m2 (decide (2 < s)) b (offer2 b v R 0 0 z w) *
      reserve r_m3 (decide (3 < s)) b (offer3 b v R 0 0 z w) *
      (factorAt (decide (2 < s)) (offer2 b v R 0 0 z w) +
       factorAt (decide (3 < s)) (offer3 b v R 0 0 z w)) ^ uh : Nat) : Int) *
    innerSpec u b e k v inc a_m1 c_m2 R z w

private def itemsMatch (u b e uh : Nat) (v inc a_m1 c_m2 : Bool) (items : List (OuterZW × PolyVec)) : Prop :=
  items.map Prod.fst = buildOuterZW (buildBlockGrid b) u b v inc ∧
  ∀ item ∈ items, ∀ k ≤ 28 - e - uh, ∀ R : Nat,
    evalPoly (R : Int) (item.2.getD k []) =
      innerSpec u b e k v inc a_m1 c_m2 R item.1.z item.1.w *
      (((factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 item.1.z item.1.w) +
         factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 item.1.z item.1.w)) ^ uh : Nat) : Int)

private theorem stepItems_preserves {u b e uh : Nat} {v inc a_m1 c_m2 : Bool}
    {items : List (OuterZW × PolyVec)} (h : itemsMatch u b e uh v inc a_m1 c_m2 items) :
    itemsMatch u b e (uh + 1) v inc a_m1 c_m2 (stepItems (28 - e - (uh + 1)) items) := by
  refine ⟨by simp [stepItems, List.map_map, Function.comp, h.1], fun item hitem k hk R => ?_⟩
  simp only [stepItems, List.mem_map] at hitem
  rcases hitem with ⟨⟨oz, vec⟩, hmem, rfl⟩
  have hoz : oz ∈ buildOuterZW (buildBlockGrid b) u b v inc := by rw [← h.1]; exact List.mem_map.mpr ⟨(oz, vec), hmem, rfl⟩
  obtain ⟨_, _, _, _, _, _, hhi⟩ := outerZW_spec u b v inc oz hoz
  rw [getD_mulLinVec, getD_take_eq _ _ _ _ (by omega), h.2 (oz, vec) hmem k (by omega) R, hhi R]; push_cast; ring

private theorem reduceZW_eval {u b e uh max_k : Nat} {v inc a_m1 c_m2 r_m3 : Bool}
    {items : List (OuterZW × PolyVec)} (h : itemsMatch u b e uh v inc a_m1 c_m2 items)
    (hmk : max_k ≤ 28 - e - uh) (k : Nat) (hk : k ≤ max_k) (o : Bool) (R : Nat) :
    let res := reduceZW (gridRadix b) (gridStarts u b) max_k c_m2 r_m3 items
    evalPoly (R : Int) ((if o then res.1 else res.2).getD k []) =
      gatherNoFall u b e uh k v inc a_m1 c_m2 r_m3 o R := by
  intro res
  have hfold : ∀ (ls : List (OuterZW × PolyVec)) (aT aF : PolyVec), (∀ item ∈ ls, item ∈ items) →
      let r := ls.foldl (fun (aT, aF) (oz, vec) =>
        if r_m3 && !oz.sz then (aT, aF)
        else
          let v2 := resOpVec r_m3 (decide (3 < gridStarts u b)) (gridRadix b) oz.q3_0 oz.q3_1
            (resOpVec c_m2 (decide (2 < gridStarts u b)) (gridRadix b) oz.p2_0 oz.p2_1 (vec.take (max_k + 1)))
          let neg := !r_m3 && oz.sz
          if oz.sw then (if neg then subVec aT v2 else addVec aT v2, aF)
          else (aT, if neg then subVec aF v2 else addVec aF v2)) (aT, aF)
      evalPoly (R : Int) (r.1.getD k []) = evalPoly (R : Int) (aT.getD k []) +
        (ls.map fun (oz, _) => if oz.sw then signAxis r_m3 oz.sz *
          ((reserve c_m2 (decide (2 < starts u b)) b (offer2 b v R 0 0 oz.z oz.w) *
            reserve r_m3 (decide (3 < starts u b)) b (offer3 b v R 0 0 oz.z oz.w) *
            (factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 oz.z oz.w) +
             factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 oz.z oz.w)) ^ uh : Nat) : Int) *
          innerSpec u b e k v inc a_m1 c_m2 R oz.z oz.w else 0).sum ∧
      evalPoly (R : Int) (r.2.getD k []) = evalPoly (R : Int) (aF.getD k []) +
        (ls.map fun (oz, _) => if !oz.sw then signAxis r_m3 oz.sz *
          ((reserve c_m2 (decide (2 < starts u b)) b (offer2 b v R 0 0 oz.z oz.w) *
            reserve r_m3 (decide (3 < starts u b)) b (offer3 b v R 0 0 oz.z oz.w) *
            (factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 oz.z oz.w) +
             factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 oz.z oz.w)) ^ uh : Nat) : Int) *
          innerSpec u b e k v inc a_m1 c_m2 R oz.z oz.w else 0).sum := by
    intro ls; induction ls with
    | nil => intros; simp
    | cons item ls ih =>
      intro aT aF hsub; rcases item with ⟨oz, vec⟩
      have hmem := hsub _ (List.mem_cons_self _ _)
      have hoz : oz ∈ buildOuterZW (buildBlockGrid b) u b v inc := by rw [← h.1]; exact List.mem_map.mpr ⟨(oz, vec), hmem, rfl⟩
      obtain ⟨_, _, _, _, hp2, hq3, _⟩ := outerZW_spec u b v inc oz hoz
      have hsub' : ∀ x ∈ ls, x ∈ items := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hv2 : evalPoly (R : Int) ((resOpVec r_m3 (decide (3 < gridStarts u b)) (gridRadix b) oz.q3_0 oz.q3_1
            (resOpVec c_m2 (decide (2 < gridStarts u b)) (gridRadix b) oz.p2_0 oz.p2_1 (vec.take (max_k + 1)))).getD k []) =
          ((reserve c_m2 (decide (2 < starts u b)) b (offer2 b v R 0 0 oz.z oz.w) *
            reserve r_m3 (decide (3 < starts u b)) b (offer3 b v R 0 0 oz.z oz.w) *
            (factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 oz.z oz.w) +
             factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 oz.z oz.w)) ^ uh : Nat) : Int) *
          innerSpec u b e k v inc a_m1 c_m2 R oz.z oz.w := by
        rw [evalPoly_resOpVec R r_m3 _ b _ _ _ _ k (hq3 R), evalPoly_resOpVec R c_m2 _ b _ _ _ _ k (hp2 R),
            getD_take_eq _ _ _ _ (by omega), h.2 (oz, vec) hmem k (by omega) R]; push_cast; ring
      cases hrm : r_m3 <;> cases hsz : oz.sz <;> cases hsw : oz.sw <;>
        simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, if_true, if_false, signAxis, zero_mul, one_mul, neg_one_mul, zero_add]
      all_goals first
        | exact ih aT aF hsub'
        | (obtain ⟨h1, h2⟩ := ih (addVec aT _) aF hsub'; exact ⟨by rw [h1, getD_addVec, hv2]; ring, h2⟩)
        | (obtain ⟨h1, h2⟩ := ih (subVec aT _) aF hsub'; exact ⟨by rw [h1, getD_subVec, hv2]; ring, h2⟩)
        | (obtain ⟨h1, h2⟩ := ih aT (addVec aF _) hsub'; exact ⟨h1, by rw [h2, getD_addVec, hv2]; ring⟩)
        | (obtain ⟨h1, h2⟩ := ih aT (subVec aF _) hsub'; exact ⟨h1, by rw [h2, getD_subVec, hv2]; ring⟩)
  obtain ⟨hT, hF⟩ := hfold items [] [] (fun _ hx => hx)
  simp only [evalPoly, zero_add] at hT hF
  have hmap_oz (G : OuterZW → Int) : (items.map fun (oz, _) => G oz).sum = ((buildOuterZW (buildBlockGrid b) u b v inc).map G).sum := by
    rw [← h.1, List.map_map]; rfl
  have hcomb : evalPoly (R : Int) ((if o then res.1 else res.2).getD k []) =
      ((buildOuterZW (buildBlockGrid b) u b v inc).map fun oz =>
        signAxis r_m3 oz.sz * signAxis o oz.sw *
        ((reserve c_m2 (decide (2 < starts u b)) b (offer2 b v R 0 0 oz.z oz.w) *
          reserve r_m3 (decide (3 < starts u b)) b (offer3 b v R 0 0 oz.z oz.w) *
          (factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 oz.z oz.w) +
           factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 oz.z oz.w)) ^ uh : Nat) : Int) *
        innerSpec u b e k v inc a_m1 c_m2 R oz.z oz.w).sum := by
    cases o
    · simp only [res, reduceZW, if_false, getD_subVec, hF, hT]; rw [hmap_oz, hmap_oz]; clear hF hT hfold
      induction buildOuterZW (buildBlockGrid b) u b v inc with
      | nil => simp
      | cons oz ozs ih => simp only [List.map_cons, List.sum_cons]; cases oz.sw <;> simp [signAxis] <;> linarith
    · simp only [res, reduceZW, if_true, hT]; rw [hmap_oz]
      congr 1; apply List.map_congr_left; intro oz _; cases oz.sw <;> simp [signAxis]
  rw [hcomb]; unfold buildOuterZW gatherNoFall
  have hflat (n : Nat) (F : Nat → List OuterZW) (G : OuterZW → Int) :
      ((List.range n).flatMap F |>.map G).sum = ∑ j ∈ range n, ((F j).map G).sum := by
    induction n with | zero => simp | succ n ih => rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  have hfmap (n : Nat) (F : Nat → Option OuterZW) (G : OuterZW → Int) :
      ((List.range n).filterMap F |>.map G).sum = ∑ j ∈ range n, match F j with | none => 0 | some oz => G oz := by
    induction n with | zero => simp | succ n ih => rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih, sum_range_succ]; cases F n <;> simp
  rw [hflat]; refine sum_congr rfl fun z hz => ?_; rw [hfmap]; refine sum_congr rfl fun w hw => ?_
  split_ifs with hemp
  · simp only [mul_zero]; symm
    refine mul_eq_zero_of_right _ (sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_)
    have hfm0 : FastEnd.fastMass b x y z w = 0 := by
      by_contra hne
      have hm := grid_mass_eq b x y z w (Nat.le_of_lt_succ (mem_range.mp hx)) (Nat.le_of_lt_succ (mem_range.mp hy))
        (Nat.le_of_lt_succ (mem_range.mp hz)) (Nat.le_of_lt_succ (mem_range.mp hw))
      have hnil := List.eq_nil_iff_forall_not_mem.mp (List.isEmpty_iff.mp hemp)
      exact hnil _ (List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (mem_range.mp hx),
        List.mem_filterMap.mpr ⟨y, List.mem_range.mpr (mem_range.mp hy), by simp [hm, hne]⟩⟩)
    simp [hfm0]
  · simp

private def uhSliceSpec (u b e uh : Nat) (inc : Bool) (sl : UhSlice) : Prop :=
  (¬inc → ∀ k ≤ 28 - e - uh, ∀ o R,
    evalPoly (R : Int) ((if o then sl.vT_000.1 else sl.vT_000.2).getD k []) =
      gatherNoFall u b e uh k true false false false false o R) ∧
  (∀ a_m1 c_m2 r_m3 : Bool,
    let de := (if inc then 2 else 0) + (if a_m1 then 2 else 0)
    let dl := (if c_m2 then 2 else 0) + (if r_m3 then 2 else 0)
    de ≤ e → uh + dl ≤ 28 - e → ∀ k ≤ 28 - e - (uh + dl), ∀ o R,
      evalPoly (R : Int) ((if o then (sl.vF a_m1 c_m2 r_m3).1 else (sl.vF a_m1 c_m2 r_m3).2).getD k []) =
        gatherNoFall u b e uh k false inc a_m1 c_m2 r_m3 o R)

private theorem evalUhSlice_spec {u b e uh : Nat} {inc : Bool}
    {cT : List (OuterZW × PolyVec)} {cF : Bool → Bool → List (OuterZW × PolyVec)}
    (hT : ¬inc → itemsMatch u b e uh true false false false cT)
    (hF : ∀ a_m1 c_m2 : Bool, ((if inc then 2 else 0) + (if a_m1 then 2 else 0)) ≤ e →
      ¬(a_m1 ∧ 1 < starts u b) → itemsMatch u b e uh false inc a_m1 c_m2 (cF a_m1 c_m2)) :
    uhSliceSpec u b e uh inc (evalUhSlice (gridRadix b) (gridStarts u b) e uh inc cT cF) := by
  have hst : gridStarts u b = starts u b := rfl
  constructor
  · intro hni k hk o R
    have hni' : inc = false := Bool.eq_false_iff.mpr hni; subst hni'
    simpa [evalUhSlice] using reduceZW_eval (hT hni) le_rfl k hk o R
  · intro a_m1 c_m2 r_m3 de dl hde hdl k hk o R
    have hres : ∀ (a c rm : Bool), (evalUhSlice (gridRadix b) (gridStarts u b) e uh inc cT cF).vF a c rm =
        let de' := (if inc then 2 else 0) + (if a then 2 else 0)
        let dl' := (if c then 2 else 0) + (if rm then 2 else 0)
        if de' > e || (a && 1 < gridStarts u b) || (c && 2 < gridStarts u b) || (rm && 3 < gridStarts u b) || uh + dl' > 28 - e then ([], [])
        else reduceZW (gridRadix b) (gridStarts u b) (28 - e - (uh + dl')) c rm (cF a c) := fun a c rm => by cases a <;> cases c <;> cases rm <;> rfl
    rw [hres]
    by_cases ha : a_m1 = true ∧ 1 < starts u b
    · have hc : (decide (de > e) || (a_m1 && decide (1 < gridStarts u b)) || (c_m2 && decide (2 < gridStarts u b)) || (r_m3 && decide (3 < gridStarts u b)) || decide (uh + dl > 28 - e)) = true := by simp [ha.1, ha.2, hst]
      simp only [de, dl, hc, if_true, ite_self, evalPoly]; symm
      exact sum_eq_zero fun z _ => sum_eq_zero fun w _ => mul_eq_zero_of_right _ (sum_eq_zero fun x _ => sum_eq_zero fun y _ => by simp [ha.1, ha.2, PairLite.reserve])
    · by_cases hcm : c_m2 = true ∧ 2 < starts u b
      · have hc : (decide (de > e) || (a_m1 && decide (1 < gridStarts u b)) || (c_m2 && decide (2 < gridStarts u b)) || (r_m3 && decide (3 < gridStarts u b)) || decide (uh + dl > 28 - e)) = true := by simp [hcm.1, hcm.2, hst]
        simp only [de, dl, hc, if_true, ite_self, evalPoly]; symm
        exact sum_eq_zero fun z _ => sum_eq_zero fun w _ => by simp [hcm.1, hcm.2, PairLite.reserve]
      · by_cases hrm : r_m3 = true ∧ 3 < starts u b
        · have hc : (decide (de > e) || (a_m1 && decide (1 < gridStarts u b)) || (c_m2 && decide (2 < gridStarts u b)) || (r_m3 && decide (3 < gridStarts u b)) || decide (uh + dl > 28 - e)) = true := by simp [hrm.1, hrm.2, hst]
          simp only [de, dl, hc, if_true, ite_self, evalPoly]; symm
          exact sum_eq_zero fun z _ => sum_eq_zero fun w _ => by simp [hrm.1, hrm.2, PairLite.reserve]
        · have hc : (decide (de > e) || (a_m1 && decide (1 < gridStarts u b)) || (c_m2 && decide (2 < gridStarts u b)) || (r_m3 && decide (3 < gridStarts u b)) || decide (uh + dl > 28 - e)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, not_lt, hst]
            exact ⟨⟨⟨⟨by omega, by cases a_m1 <;> simp_all⟩, by cases c_m2 <;> simp_all⟩, by cases r_m3 <;> simp_all⟩, by omega⟩
          simp only [de, dl, hc, Bool.false_eq_true, if_false]
          exact reduceZW_eval (hF a_m1 c_m2 hde ha) (by omega) k hk o R

private theorem fallNat_eq (n k : Nat) : fallNat n k = PairLite.fall n k := by
  induction k with | zero => rfl | succ k ih => simp [fallNat, PairLite.fall, ih]

private theorem combineAtL_coeff_eq {u b e l : Nat} {inc : Bool} {s0 s2 s4 : UhSlice}
    (hel : e + l ≤ 28) (hs0 : uhSliceSpec u b e l inc s0)
    (hs2 : 2 ≤ l → uhSliceSpec u b e (l - 2) inc s2)
    (hs4 : 4 ≤ l → uhSliceSpec u b e (l - 4) inc s4)
    (k : Nat) (hk : k + e + l ≤ 28) (o : Bool) (s : Nat) (hs : s ≤ k + e + l) :
    let res := combineAtL e l inc s0 s2 s4
    let pair := if o then res.2 else res.1
    (pair.1.getD k []).getD s 0 = (K u b k e l inc o 0 s : Int) ∧
    (pair.2.getD k []).getD s 0 = (K u b k e l inc o 1 s + K u b k e l inc o 2 s : Int) := by
  intro res pair
  have hterm (v a c rm : Bool) (R : Nat) :
      PairLite.calcSum u b k (lanes e l) v R (mask4 inc a c rm) (mask4 a c rm o) =
        let de := (if inc then 2 else 0) + (if a then 2 else 0)
        let dl := (if c then 2 else 0) + (if rm then 2 else 0)
        ((fallNat e de * fallNat l dl : Nat) : Int) * gatherNoFall u b e (l - dl) k v inc a c rm o R := by
    rw [pairLite_calcSum_expand]
    have hrcF : roleCount (mask4 inc a c rm) false = (if inc then 2 else 0) + (if a then 2 else 0) := rfl
    have hrcT : roleCount (mask4 inc a c rm) true = (if c then 2 else 0) + (if rm then 2 else 0) := rfl
    simp only [hrcF, hrcT, fallNat_eq, gatherNoFall, innerSpec, mul_comm (fall l _) (fall e _)]
  have hfall_zero (n m : Nat) (h : n < m) : fallNat n m = 0 := by
    rw [fallNat_eq, fallLite]; exact Nat.descFactorial_eq_zero_iff_lt.mpr h
  have hceval (R : Nat) :
      evalPoly (R : Int) (pair.1.getD k []) = (channelEval u b k (lanes e l) inc o 0 R : Int) ∧
      evalPoly (R : Int) (pair.2.getD k []) = (channelEval u b k (lanes e l) inc o 1 R : Int) + (channelEval u b k (lanes e l) inc o 2 R : Int) := by
    obtain ⟨hev, hod⟩ := channelEval_expand u b k e l inc o R
    have hpick (a c rm : Bool) (hne : (inc || a || c || rm) = true) :
        let de := (if inc then 2 else 0) + (if a then 2 else 0)
        let dl := (if c then 2 else 0) + (if rm then 2 else 0)
        (if de > e || dl > l then (0 : Int)
         else (if de == 0 then (fallNat e 0 : Int) else if de == 2 then (fallNat e 2 : Int) else (fallNat e 4 : Int)) *
              (if dl == 0 then (fallNat l 0 : Int) else if dl == 2 then (fallNat l 2 : Int) else (fallNat l 4 : Int)) *
              evalPoly (R : Int) ((if o then ((if dl == 0 then s0 else if dl == 2 then s2 else s4).vF a c rm).1
                                   else ((if dl == 0 then s0 else if dl == 2 then s2 else s4).vF a c rm).2).getD k [])) =
        PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c rm) (mask4 a c rm o) := by
      intro de dl; rw [hterm]
      by_cases hgt : de > e ∨ dl > l
      · have hc : (decide (de > e) || decide (dl > l)) = true := by rcases hgt with h | h <;> simp [h]
        simp only [hc, if_true]; rcases hgt with h | h <;> simp [hfall_zero _ _ h]
      · push_neg at hgt; have hc : (decide (de > e) || decide (dl > l)) = false := by simp [hgt.1, hgt.2]
        simp only [hc, Bool.false_eq_true, if_false]
        have hde_c : de = 0 ∨ de = 2 ∨ de = 4 := by unfold de; cases inc <;> cases a <;> simp
        have hdl_c : dl = 0 ∨ dl = 2 ∨ dl = 4 := by unfold dl; cases c <;> cases rm <;> simp
        have hfe : (if de == 0 then (fallNat e 0 : Int) else if de == 2 then (fallNat e 2 : Int) else (fallNat e 4 : Int)) = (fallNat e de : Int) := by rcases hde_c with h | h | h <;> simp [h]
        have hfl : (if dl == 0 then (fallNat l 0 : Int) else if dl == 2 then (fallNat l 2 : Int) else (fallNat l 4 : Int)) = (fallNat l dl : Int) := by rcases hdl_c with h | h | h <;> simp [h]
        rw [hfe, hfl]
        rcases hdl_c with h | h | h
        · simp only [h, beq_self_eq_true, if_true, Nat.sub_zero]; rw [hs0.2 a c rm hgt.1 (by omega) k (by omega) o R]; push_cast; ring
        · simp only [h, beq_self_eq_true, if_true, if_false]; rw [(hs2 (by omega)).2 a c rm hgt.1 (by omega) k (by omega) o R]; push_cast; ring
        · simp only [h, beq_self_eq_true, if_true, if_false]; rw [(hs4 (by omega)).2 a c rm hgt.1 (by omega) k (by omega) o R]; push_cast; ring
    constructor
    · rw [hev]; cases inc
      · have h0 := hs0.1 (by decide) k (by omega) o R; have ht := hterm true false false false R
        cases o <;> simp only [pair, res, combineAtL, if_true, if_false, getD_scaleVec, h0, ht, fallNat, Nat.cast_one, mul_one, Nat.sub_zero] <;> ring
      · cases o <;> simp [pair, res, combineAtL, evalPoly]
    · rw [hod]
      have hexp : ∀ o' : Bool,
          evalPoly (R : Int) ((if o' then (combineAtL e l inc s0 s2 s4).2.2 else (combineAtL e l inc s0 s2 s4).1.2).getD k []) =
          (if inc then 0 else 2 * (evalPoly (R : Int) ((if o' then (s0.vF false false false).1 else (s0.vF false false false).2).getD k []) -
            evalPoly (R : Int) ((if o' then s0.vT_000.1 else s0.vT_000.2).getD k []))) +
          ∑ a : Bool, ∑ c : Bool, ∑ rm : Bool,
            if inc || a || c || rm then PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c rm) (mask4 a c rm o') else 0 := by
        intro o'
        cases o' <;> simp only [combineAtL, if_true, if_false, getD_addVec, getD_scaleVec, getD_subVec, evalPoly, Fintype.sum_bool, fallNat, Nat.cast_one, mul_one] <;>
          cases inc <;> simp only [Bool.false_or, Bool.true_or, Bool.not_true, Bool.not_false, if_true, if_false, evalPoly, getD_addVec, getD_scaleVec, zero_add, add_zero] <;>
          simp_rw [← hpick] <;> ring
      rw [hexp o]; cases inc
      · have hT0 := hs0.1 (by decide) k (by omega) o R
        have hF0 := hs0.2 false false false (by decide) (by omega) k (by omega) o R
        simp only [if_false, hT0, hF0, hterm true false false false R, hterm false false false false R, fallNat, Nat.cast_one, mul_one, Nat.sub_zero]; ring
      · simp
  have hlen : populationSize k (lanes e l) = k + e + l := by simp [populationSize, lanes]; omega
  have hK (tag : Fin 3) (j : Nat) (hj : j ≤ k + e + l) : channel u b k (lanes e l) inc o j tag = K u b k e l inc o tag.val j := by
    rw [← Direct.rate_eq tag hk hj, Direct.rate_fetch tag hk hj, fetchEq u b e l (28 - (e + l)) inc o tag k j (by omega) hj]
  constructor
  · exact poly_coeff_eq_of_eval_eq _ _ _ (fun R => by
      rw [(hceval R).1, ← channelPoly, hlen]; simp only [poly, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      exact sum_congr rfl fun j hj => by rw [hK 0 j (Nat.le_of_lt_succ (mem_range.mp hj))]) s (Nat.lt_succ_of_le hs)
  · simpa [Nat.cast_add] using poly_coeff_eq_of_eval_eq _ _ _ (fun R => by
      rw [(hceval R).2, ← channelPoly, ← channelPoly, hlen]
      simp only [poly, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ← sum_add_distrib, ← add_mul]
      exact sum_congr rfl fun j hj => by
        have hj' := Nat.le_of_lt_succ (mem_range.mp hj); rw [hK 1 j hj', hK 2 j hj', Nat.cast_add]) s (Nat.lt_succ_of_le hs)

private theorem unitList_getD (r j : Nat) (hj : j < 29) :
    (unitList r).getD j 1 = 4 * (16 * r) ^ (j + 1) := by
  have hgo : ∀ (cur rem idx : Nat), idx < rem → (unitList.go (16 * r) cur rem).getD idx 1 = cur * (16 * r) ^ idx := by
    intro cur rem; induction rem generalizing cur with
    | zero => intro _ h; omega
    | succ rem ih =>
      intro idx hidx; cases idx with
      | zero => simp [unitList.go]
      | succ idx' => simp only [unitList.go, List.getD_cons_succ]; rw [ih (cur * (16 * r)) idx' (by omega)]; ring
  simpa [unitList, pow_succ', mul_assoc] using hgo (4 * (16 * r)) 29 j hj

private theorem interleaveV_getD (unit_j : Nat) :
    ∀ (rem : Nat) (ef of_ et ot : Poly) (r : Nat), r < 4 * rem →
      (interleaveV unit_j rem ef of_ et ot).getD r 0 =
        let s := r / 4
        let p := if r % 4 ≥ 2 then (if r % 2 = 0 then et else ot) else (if r % 2 = 0 then ef else of_)
        ceilDiv ((p.getD s 0).toNat <<< 304) unit_j
  | 0, _, _, _, _, _, hr => by omega
  | rem + 1, ef, of_, et, ot, r, hr => by
    unfold interleaveV
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | rfl | rfl | h4
    · simp [List.headD, List.getD_eq_getElem?_getD]; cases ef <;> rfl
    · simp [List.headD, List.getD_eq_getElem?_getD]; cases of_ <;> rfl
    · simp [List.headD, List.getD_eq_getElem?_getD]; cases et <;> rfl
    · simp [List.headD, List.getD_eq_getElem?_getD]; cases ot <;> rfl
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le h4
      simp only [show 4 + r' = r' + 4 by omega, List.getD_cons_succ]
      rw [interleaveV_getD unit_j rem ef.tail of_.tail et.tail ot.tail r' (by omega)]
      have hdiv : (r' + 4) / 4 = r' / 4 + 1 := by omega
      have hmod4 : (r' + 4) % 4 = r' % 4 := by omega
      have hmod2 : (r' + 4) % 2 = r' % 2 := by omega
      have htail (p : Poly) (i : Nat) : p.tail.getD i 0 = p.getD (i + 1) 0 := by cases p <;> simp
      simp only [hdiv, hmod4, hmod2]
      split_ifs <;> simp [htail]

private theorem buildVRowsAtEL_getD (units : List Nat) (d : Nat) :
    ∀ (rem k0 : Nat) (ef of_ et ot : PolyVec) (k : Nat), k < rem →
      (buildVRowsAtEL units d rem k0 ef of_ et ot).getD k [] =
        interleaveV (units.getD (k0 + k + d) 1) (k0 + k + d + 1)
          (ef.getD k []) (of_.getD k []) (et.getD k []) (ot.getD k [])
  | 0, _, _, _, _, _, _, hk => by omega
  | rem + 1, k0, ef, of_, et, ot, 0, _ => by
    simp only [buildVRowsAtEL, List.getD_cons_zero, Nat.add_zero]
    have h0 (v : PolyVec) : v.headD [] = v.getD 0 [] := by cases v <;> simp
    simp [h0]
  | rem + 1, k0, ef, of_, et, ot, k + 1, hk => by
    simp only [buildVRowsAtEL, List.getD_cons_succ]
    rw [buildVRowsAtEL_getD units d rem (k0 + 1) ef.tail of_.tail et.tail ot.tail k (by omega)]
    have htail (v : PolyVec) (i : Nat) : v.tail.getD i [] = v.getD (i + 1) [] := by cases v <;> simp
    simp [htail, show k0 + 1 + k + d = k0 + (k + 1) + d by omega]

private theorem K_eq_zero_of_inc_lt {u b k e l s : Nat} {o : Bool} (tag : Fin 3)
    (h : k + e + l ≤ 28) (hs : s ≤ k + e + l) (hst : 0 < starts u b) :
    K u b k e l true o tag.val s = 0 := by
  have hzero (R : Nat) : channelEval u b k (lanes e l) true o tag R = 0 := by
    have hcalc (v a c r : Bool) : PairLite.calcSum u b k (lanes e l) v R (mask4 true a c r) (mask4 a c r o) = 0 := by
      rw [pairLite_calcSum_expand]
      exact mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp [PairLite.reserve, hst]))
    have h1 := channelEval_expand u b k e l true o R
    fin_cases tag
    · have := h1.1; simp at this; exact Int.ofNat_eq_zero.mp this
    · have := h1.2; simp [hcalc] at this; omega
    · have := h1.2; simp [hcalc] at this; omega
  have hlen : populationSize k (lanes e l) = k + e + l := by simp [populationSize, lanes]; omega
  have hpoly := channelPoly u b k (lanes e l) true o tag 1
  rw [hzero 1, hlen] at hpoly
  have hle := Finset.single_le_sum (f := fun j => channel u b k (lanes e l) true o j tag * 1 ^ j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hs))
  simp only [one_pow, mul_one] at hle
  rw [← Direct.rate_eq tag h hs, Direct.rate_fetch tag h hs,
    fetchEq u b e l (28 - (e + l)) true o tag k s (by omega) hs, Nat.eq_zero_of_le_zero (hle.trans_eq hpoly)]

private theorem K_eq_zero_of_e_pos_low_zero {u b k e l s : Nat} {inc o : Bool} (tag : Fin 3)
    (h : k + e + l ≤ 28) (hs : s ≤ k + e + l) (h0 : 0 < starts u b) (h1 : 1 < starts u b) (he : 0 < e) :
    K u b k e l inc o tag.val s = 0 := by
  have hzero (R : Nat) : channelEval u b k (lanes e l) inc o tag R = 0 := by
    have hcalc (v a c r : Bool) : PairLite.calcSum u b k (lanes e l) v R (mask4 inc a c r) (mask4 a c r o) = 0 := by
      rw [pairLite_calcSum_expand]
      exact mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (sum_eq_zero fun x _ => sum_eq_zero fun y _ => by
          by_cases hfm : FastEnd.fastMass b x y _ _ = 0
          · simp [hfm]
          · cases inc
            · cases a
              · simp [hfm, PairLite.factorAt, h0, h1, roleCount, mask4, zero_pow (Nat.ne_of_gt he)]
              · simp [hfm, PairLite.reserve, h1]
            · simp [hfm, PairLite.reserve, h0]))
    have hex := channelEval_expand u b k e l inc o R
    fin_cases tag
    · have := hex.1; simp [hcalc] at this; exact Int.ofNat_eq_zero.mp this
    · have := hex.2; simp [hcalc] at this; omega
    · have := hex.2; simp [hcalc] at this; omega
  have hlen : populationSize k (lanes e l) = k + e + l := by simp [populationSize, lanes]; omega
  have hpoly := channelPoly u b k (lanes e l) inc o tag 1
  rw [hzero 1, hlen] at hpoly
  have hle := Finset.single_le_sum (f := fun j => channel u b k (lanes e l) inc o j tag * 1 ^ j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hs))
  simp only [one_pow, mul_one] at hle
  rw [← Direct.rate_eq tag h hs, Direct.rate_fetch tag h hs,
    fetchEq u b e l (28 - (e + l)) inc o tag k s (by omega) hs, Nat.eq_zero_of_le_zero (hle.trans_eq hpoly)]

private theorem buildChannelL_getD {u b e : Nat} {inc : Bool} (he : e ≤ 28) :
    ∀ (rem l0 : Nat)
      (cT cFFT cFFF cFTT cFTF : List (OuterZW × PolyVec))
      (w1 w2 w3 w4 : UhSlice),
      l0 + rem ≤ 28 - e + 1 →
      (¬inc → itemsMatch u b e l0 true false false false cT) →
      (∀ a c : Bool, ((if inc then 2 else 0) + (if a then 2 else 0)) ≤ e → ¬(a ∧ 1 < starts u b) →
        itemsMatch u b e l0 false inc a c
          (match a, c with | false, true => cFFT | false, false => cFFF | true, true => cFTT | true, false => cFTF)) →
      (1 ≤ l0 → uhSliceSpec u b e (l0 - 1) inc w1) →
      (2 ≤ l0 → uhSliceSpec u b e (l0 - 2) inc w2) →
      (3 ≤ l0 → uhSliceSpec u b e (l0 - 3) inc w3) →
      (4 ≤ l0 → uhSliceSpec u b e (l0 - 4) inc w4) →
      ∀ l < rem, ∀ k ≤ 28 - (e + (l0 + l)), ∀ r < 4 * (k + (e + (l0 + l)) + 1),
        let v := (((buildChannelL (unitList (gridRadix b)) (gridRadix b) (gridStarts u b) e (28 - e) inc rem l0
          cT cFFT cFFF cFTT cFTF w1 w2 w3 w4).getD l []).getD k []).getD r 0
        count u b k (e + (l0 + l)) e inc r * 2 ^ 304 ≤ v * Dot.unit b (k + (e + (l0 + l)))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl => by omega
  | rem + 1, l0, cT, cFFT, cFFF, cFTT, cFTF, w1, w2, w3, w4, hlim, hT, hF, hw1, hw2, hw3, hw4, l, hl, k, hk, r, hr => by
    set s0 := evalUhSlice (gridRadix b) (gridStarts u b) e l0 inc cT
      (fun a c => match a, c with | false, true => cFFT | false, false => cFFF | true, true => cFTT | true, false => cFTF)
    have hs0 : uhSliceSpec u b e l0 inc s0 := evalUhSlice_spec hT hF
    cases l with
    | zero =>
      have hget : (buildChannelL (unitList (gridRadix b)) (gridRadix b) (gridStarts u b) e (28 - e) inc (rem + 1) l0
          cT cFFT cFFF cFTT cFTF w1 w2 w3 w4).getD 0 [] =
          buildVRowsAtEL (unitList (gridRadix b)) (e + l0) (28 - (e + l0) + 1) 0
            (combineAtL e l0 inc s0 w2 w4).1.1 (combineAtL e l0 inc s0 w2 w4).1.2
            (combineAtL e l0 inc s0 w2 w4).2.1 (combineAtL e l0 inc s0 w2 w4).2.2 := by
        cases rem <;> rfl
      simp only [Nat.add_zero] at hk hr ⊢
      rw [hget, buildVRowsAtEL_getD _ _ _ _ _ _ _ _ k (by omega)]
      simp only [Nat.zero_add]
      rw [interleaveV_getD _ _ _ _ _ _ r hr, unitList_getD _ (k + (e + l0)) (by omega)]
      have hc := combineAtL_coeff_eq (by omega) hs0 hw2 hw4 k (by omega) (decide (r % 4 ≥ 2)) (r / 4) (by omega)
      have hcnt : count u b k (e + l0) e inc r =
          (if r % 2 = 0 then (if decide (r % 4 ≥ 2) then (combineAtL e l0 inc s0 w2 w4).2.1 else (combineAtL e l0 inc s0 w2 w4).1.1).getD k []
           else (if decide (r % 4 ≥ 2) then (combineAtL e l0 inc s0 w2 w4).2.2 else (combineAtL e l0 inc s0 w2 w4).1.2).getD k []).getD (r / 4) 0 |>.toNat := by
        unfold count
        rw [Nat.add_sub_cancel_left]
        cases ho : decide (r % 4 ≥ 2) <;> simp only [ho, if_true, if_false] at hc ⊢ <;>
          by_cases hev : r % 2 = 0 <;> simp [hev, hc.1, hc.2]
      have hDpos : 0 < Dot.unit b (k + (e + l0)) := by unfold Dot.unit FastRows.radix; split_ifs <;> positivity
      have hD : 4 * (16 * gridRadix b) ^ (k + (e + l0) + 1) = Dot.unit b (k + (e + l0)) := rfl
      rw [hD, hcnt]
      have hge := ceiling_ge (((if r % 4 ≥ 2 then (if r % 2 = 0 then (combineAtL e l0 inc s0 w2 w4).2.1 else (combineAtL e l0 inc s0 w2 w4).2.2).getD k []
        else (if r % 2 = 0 then (combineAtL e l0 inc s0 w2 w4).1.1 else (combineAtL e l0 inc s0 w2 w4).1.2).getD k []).getD (r / 4) 0).toNat * 2 ^ 304)
        (Dot.unit b (k + (e + l0))) hDpos
      have hpick : (if r % 2 = 0 then (if decide (r % 4 ≥ 2) then (combineAtL e l0 inc s0 w2 w4).2.1 else (combineAtL e l0 inc s0 w2 w4).1.1).getD k []
          else (if decide (r % 4 ≥ 2) then (combineAtL e l0 inc s0 w2 w4).2.2 else (combineAtL e l0 inc s0 w2 w4).1.2).getD k []) =
          (if r % 4 ≥ 2 then (if r % 2 = 0 then (combineAtL e l0 inc s0 w2 w4).2.1 else (combineAtL e l0 inc s0 w2 w4).2.2).getD k []
           else (if r % 2 = 0 then (combineAtL e l0 inc s0 w2 w4).1.1 else (combineAtL e l0 inc s0 w2 w4).1.2).getD k []) := by
        by_cases h4 : r % 4 ≥ 2 <;> by_cases h2 : r % 2 = 0 <;> simp [h4, h2]
      rw [hpick]
      simpa [ceilDiv, ceilRatio, Nat.shiftLeft_eq] using hge
    | succ l' =>
      cases rem with
      | zero => omega
      | succ rem' =>
        have hstep := buildChannelL_getD (u := u) (b := b) (e := e) (inc := inc) he (rem' + 1) (l0 + 1)
          (stepItems (28 - e - (l0 + 1)) cT) (stepItems (28 - e - (l0 + 1)) cFFT)
          (stepItems (28 - e - (l0 + 1)) cFFF) (stepItems (28 - e - (l0 + 1)) cFTT)
          (stepItems (28 - e - (l0 + 1)) cFTF) s0 w1 w2 w3 (by omega)
          (fun hni => stepItems_preserves (hT hni))
          (fun a c hde ha => by cases a <;> cases c <;> exact stepItems_preserves (hF _ _ hde ha))
          (fun _ => by simpa using hs0) (fun _ => by simpa using hw1 (by omega))
          (fun _ => by simpa using hw2 (by omega)) (fun _ => by simpa using hw3 (by omega))
          l' (by omega) k (by omega) r (by omega)
        simpa [buildChannelL, show l0 + (l' + 1) = l0 + 1 + l' by omega] using hstep

private theorem buildChannelE_getD {f : Nat} {inc : Bool} (hf : f ≤ 4) :
    let u := if f == 2 then 32 else if f == 3 then 64 else 16
    let b := if f == 0 then 0 else if f ≤ 3 then 1 else 2
    let ozF := buildOuterZW (buildBlockGrid b) u b false inc
    let ozT := if inc then [] else buildOuterZW (buildBlockGrid b) u b true inc
    ∀ (rem e0 : Nat), e0 + rem = (if f ≤ 2 then 1 else 29) →
      ∀ e < rem, ∀ l < (if f == 0 then 1 else 28 - (e0 + e) + 1),
      ∀ k ≤ 28 - (e0 + e + l), ∀ r < 4 * (k + (e0 + e + l) + 1),
        let v := ((((buildChannelE (unitList (gridRadix b)) f (gridRadix b) (gridStarts u b) inc ozF ozT rem e0).getD e []).getD l []).getD k []).getD r 0
        count u b k (e0 + e + l) (e0 + e) inc r * 2 ^ 304 ≤ v * Dot.unit b (k + (e0 + e + l)) := by
  intro u b ozF ozT rem
  induction rem with
  | zero => intro _ _ _ he; omega
  | succ rem ih =>
    intro e0 he0 e he l hl k hk r hr
    have he0_le : e0 ≤ 28 := by split_ifs at he0 <;> omega
    cases e with
    | zero =>
      simp only [Nat.add_zero, buildChannelE, List.getD_cons_zero] at hl hk hr ⊢
      have hT0 : ¬inc → itemsMatch u b e0 0 true false false false
          (if inc then [] else ozT.map fun oz => (oz, (computeInnerPair oz (28 - e0) e0 false).2)) := by
        intro hni; have hni' := Bool.eq_false_iff.mpr hni; subst hni'
        refine ⟨by simp [ozT, List.map_map, Function.comp], fun item hitem k hk R => ?_⟩
        simp only [if_false, List.mem_map] at hitem; rcases hitem with ⟨oz, hoz, rfl⟩
        simpa [ozT] using computeInnerPair_eval u b e0 true false false false he0_le oz hoz k (by omega) R
      have hF0 : ∀ a c : Bool, ((if inc then 2 else 0) + (if a then 2 else 0)) ≤ e0 → ¬(a ∧ 1 < starts u b) →
          itemsMatch u b e0 0 false inc a c
            (match a, c with
             | false, true => (if (if inc then 2 else 0) > e0 then [] else ozF.map fun oz => let p := computeInnerPair oz (28 - e0) (e0 - (if inc then 2 else 0)) false; (oz, p.1, p.2)).map fun (oz, cT, _) => (oz, cT)
             | false, false => (if (if inc then 2 else 0) > e0 then [] else ozF.map fun oz => let p := computeInnerPair oz (28 - e0) (e0 - (if inc then 2 else 0)) false; (oz, p.1, p.2)).map fun (oz, _, cF) => (oz, cF)
             | true, true => (if (if inc then 2 else 0) + 2 > e0 || 1 < gridStarts u b then [] else ozF.map fun oz => let p := computeInnerPair oz (28 - e0) (e0 - ((if inc then 2 else 0) + 2)) true; (oz, p.1, p.2)).map fun (oz, cT, _) => (oz, cT)
             | true, false => (if (if inc then 2 else 0) + 2 > e0 || 1 < gridStarts u b then [] else ozF.map fun oz => let p := computeInnerPair oz (28 - e0) (e0 - ((if inc then 2 else 0) + 2)) true; (oz, p.1, p.2)).map fun (oz, _, cF) => (oz, cF)) := by
        intro a c hde ha; cases a
        · have hng : ¬((if inc then 2 else 0) > e0) := by omega
          cases c <;> refine ⟨by simp [hng, ozF, List.map_map, Function.comp], fun item hitem k hk R => ?_⟩
          · simp only [hng, if_false, List.mem_map] at hitem; rcases hitem with ⟨⟨oz, cT, cF⟩, hm, rfl⟩
            simp only [List.mem_map] at hm; rcases hm with ⟨oz', hoz', heq⟩; injection heq with h1 _ h3; subst h1; subst h3
            simpa using computeInnerPair_eval u b e0 false inc false false he0_le oz' hoz' k (by omega) R
          · simp only [hng, if_false, List.mem_map] at hitem; rcases hitem with ⟨⟨oz, cT, cF⟩, hm, rfl⟩
            simp only [List.mem_map] at hm; rcases hm with ⟨oz', hoz', heq⟩; injection heq with h1 h2 _; subst h1; subst h2
            simpa using computeInnerPair_eval u b e0 false inc false true he0_le oz' hoz' k (by omega) R
        · have hc : (decide ((if inc then 2 else 0) + 2 > e0) || decide (1 < gridStarts u b)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, fun h => ha ⟨rfl, h⟩⟩
          cases c <;> refine ⟨by simp [hc, ozF, List.map_map, Function.comp], fun item hitem k hk R => ?_⟩
          · simp only [hc, Bool.false_eq_true, if_false, List.mem_map] at hitem; rcases hitem with ⟨⟨oz, cT, cF⟩, hm, rfl⟩
            simp only [List.mem_map] at hm; rcases hm with ⟨oz', hoz', heq⟩; injection heq with h1 _ h3; subst h1; subst h3
            simpa using computeInnerPair_eval u b e0 false inc true false he0_le oz' hoz' k (by omega) R
          · simp only [hc, Bool.false_eq_true, if_false, List.mem_map] at hitem; rcases hitem with ⟨⟨oz, cT, cF⟩, hm, rfl⟩
            simp only [List.mem_map] at hm; rcases hm with ⟨oz', hoz', heq⟩; injection heq with h1 h2 _; subst h1; subst h2
            simpa using computeInnerPair_eval u b e0 false inc true true he0_le oz' hoz' k (by omega) R
      simpa using buildChannelL_getD (u := u) (b := b) (e := e0) (inc := inc) he0_le
        (if f == 0 then 1 else 28 - e0 + 1) 0 _ _ _ _ _
        emptyUhSlice emptyUhSlice emptyUhSlice emptyUhSlice (by split_ifs <;> omega)
        hT0 hF0 (by omega) (by omega) (by omega) (by omega) l hl k hk r hr
    | succ e' =>
      simpa [buildChannelE, show e0 + (e' + 1) = e0 + 1 + e' by omega] using
        ih (e0 + 1) (by omega) e' (by omega) l (by simpa [show e0 + 1 + e' = e0 + (e' + 1) by omega] using hl)
          k (by omega) r (by omega)

private theorem count_family_eq {u b k d e r : Nat} {i : Bool}
    (hu : Width u) (hb : b < 8) (hkd : k + d ≤ 28) (hed : e ≤ d) (hr : r < 4 * (k + d + 1)) :
    count u b k d e i r =
      count (Bank.width (Bank.index u b)) (Bank.block (Bank.index u b)) k d e i r := by
  have hrK (tag : Fin 3) :
      K u b k e (d - e) i (decide (r % 4 ≥ 2)) tag.val (r / 4) =
      K (Bank.width (Bank.index u b)) (Bank.block (Bank.index u b)) k e (d - e) i (decide (r % 4 ≥ 2)) tag.val (r / 4) := by
    rw [← Direct.rate_eq tag (by omega) (by omega), ← Direct.rate_eq tag (by omega) (by omega)]
    simp only [Direct.rate, Bank.representative hu b]
  unfold count
  split_ifs
  · exact hrK 0
  · rw [hrK 1, hrK 2]

theorem buildRates04_valid {u b k d e r : Nat} {i : Bool}
    (hu : Width u) (hb : b < 8) (hkd : k + d ≤ 28) (hed : e ≤ d) (hr : r < 4 * (k + d + 1))
    (h0 : b = 0 → i = false ∧ d = 0) :
    let ch := buildRates04.getChannel u b i
    let v := (((ch.getD e []).getD (d - e) []).getD k []).getD r 0
    count u b k d e i r * 2 ^ 304 ≤ v * Dot.unit b (k + d) := by
  have hrep := count_family_eq hu hb hkd hed hr
  by_cases hb0 : b = 0
  · subst hb0
    obtain ⟨rfl, rfl⟩ := h0 rfl
    have he0 : e = 0 := by omega
    subst he0
    rw [hrep]
    have hidx : Bank.index u 0 = 0 := rfl
    simp only [hidx, Bank.width, Bank.block, if_true, if_false, Rates04.getChannel, buildRates04]
    simpa [buildChannelV] using buildChannelE_getD (f := 0) (inc := false) (by decide) 1 0 rfl 0 (by decide) 0 (by decide) k (by omega) r (by omega)
  · by_cases hb1 : b = 1
    · subst hb1
      cases i
      · rcases hu with rfl | rfl | rfl
        · -- u = 16, b = 1, i = false (`f = 1`)
          by_cases he0 : e = 0
          · subst he0
            simp only [Rates04.getChannel, buildRates04, if_true, if_false]
            simpa [buildChannelV] using buildChannelE_getD (f := 1) (inc := false) (by decide) 1 0 rfl 0 (by decide) d (by omega) k (by omega) r (by omega)
          · have hzero : count 16 1 k d e false r = 0 := by
              unfold count; split_ifs
              · exact K_eq_zero_of_e_pos_low_zero 0 (by omega) (by omega) (by decide) (by decide) (by omega)
              · rw [K_eq_zero_of_e_pos_low_zero 1 (by omega) (by omega) (by decide) (by decide) (by omega),
                    K_eq_zero_of_e_pos_low_zero 2 (by omega) (by omega) (by decide) (by decide) (by omega)]
            simp [hzero]
        · -- u = 32, b = 1, i = false (`f = 2`)
          by_cases he0 : e = 0
          · subst he0
            simp only [Rates04.getChannel, buildRates04, if_true, if_false]
            simpa [buildChannelV] using buildChannelE_getD (f := 2) (inc := false) (by decide) 1 0 rfl 0 (by decide) d (by omega) k (by omega) r (by omega)
          · have hzero : count 32 1 k d e false r = 0 := by
              unfold count; split_ifs
              · exact K_eq_zero_of_e_pos_low_zero 0 (by omega) (by omega) (by decide) (by decide) (by omega)
              · rw [K_eq_zero_of_e_pos_low_zero 1 (by omega) (by omega) (by decide) (by decide) (by omega),
                    K_eq_zero_of_e_pos_low_zero 2 (by omega) (by omega) (by decide) (by decide) (by omega)]
            simp [hzero]
        · -- u = 64, b = 1, i = false (`f = 3`)
          simp only [Rates04.getChannel, buildRates04, if_true, if_false]
          simpa [buildChannelV, Nat.add_sub_of_le hed] using
            buildChannelE_getD (f := 3) (inc := false) (by decide) 29 0 rfl e (by omega) (d - e) (by omega) k (by omega) r (by omega)
      · -- b = 1, i = true (`0 < starts u 1` => `count = 0`)
        have hst : 0 < starts u 1 := by rcases hu with rfl | rfl | rfl <;> decide
        have hzero : count u 1 k d e true r = 0 := by
          unfold count; split_ifs
          · exact K_eq_zero_of_inc_lt 0 (by omega) (by omega) hst
          · rw [K_eq_zero_of_inc_lt 1 (by omega) (by omega) hst, K_eq_zero_of_inc_lt 2 (by omega) (by omega) hst]
        simp [hzero]
    · -- `2 ≤ b < 8` (`f = 4`, `Dot.unit b = Dot.unit 2`)
      have hunit : Dot.unit b (k + d) = Dot.unit 2 (k + d) := by
        unfold Dot.unit FastRows.radix; split_ifs <;> omega
      have hidx : Bank.index u b = 4 := by unfold Bank.index; split_ifs <;> omega
      rw [hrep, hunit]
      simp only [hidx, Bank.width, Bank.block, if_false, if_true, show ¬(4 = 0) by decide,
        show ¬(4 = 2) by decide, show ¬(4 = 3) by decide, show ¬(4 ≤ 3) by decide,
        Rates04.getChannel, buildRates04, show (b == 0) = false from beq_false_of_ne hb0,
        show (b == 1) = false from beq_false_of_ne hb1]
      cases i <;>
        simpa [buildChannelV, Nat.add_sub_of_le hed] using
          buildChannelE_getD (f := 4) (inc := _) (by decide) 29 0 rfl e (by omega) (d - e) (by omega) k (by omega) r (by omega)

#print axioms buildRates04_valid

end Uniform2754.LateProduct.FastDP
