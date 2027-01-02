import Uniform2752FinalPProductRankCertEq
import Uniform2752FinalPProductEventsV2
import Uniform2754ChainActiveRole
import Uniform2754SmallGrid
import Uniform2754ChainBinsWeights

/-!
Statement and proofs; built by the lead before landing.

Port of part 1 of carbon-a1 `Uniform2752FinalPProductRanksV2` (lines 203-543, 1150-1531):
shape parameters, `peelWords`, `getCum4 = ChainMask.lookup` (carbon §2) and `PolyAB` evaluation/degree lemmas (§4a). Namespace `Uniform2754.ChainDetailed.Product.RankCert`, on the definitions of
`Uniform2752FinalPProductRankCertDefs`. Zero open inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product.RankCert

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open scoped Classical BigOperators

theorem mem_filter_iff {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} {x : α} :
    x ∈ @Finset.filter α P instDec s ↔ x ∈ s ∧ P x :=
  @Finset.mem_filter α P instDec s x

theorem filter_congr_iff {α : Type} {P Q : α → Prop}
    {instP : DecidablePred P} {instQ : DecidablePred Q} {s : Finset α}
    (h : ∀ x ∈ s, P x ↔ Q x) :
    @Finset.filter α P instP s = @Finset.filter α Q instQ s :=
  @Finset.filter_congr α P Q instP instQ s h

theorem filter_eq_empty_iff' {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} :
    @Finset.filter α P instDec s = ∅ ↔ ∀ x ∈ s, ¬ P x :=
  @Finset.filter_eq_empty_iff α P instDec s

theorem card_filter_eq_sum_ite {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} :
    (@Finset.filter α P instDec s).card = ∑ x ∈ s, @ite _ (P x) (instDec x) 1 0 :=
  @Finset.card_filter α P instDec s

theorem sum_filter_eq_sum_ite {α β : Type} [AddCommMonoid β]
    {P : α → Prop} {instDec : DecidablePred P} {s : Finset α} {f : α → β} :
    (∑ x ∈ @Finset.filter α P instDec s, f x) =
      ∑ x ∈ s, @ite _ (P x) (instDec x) (f x) 0 :=
  Finset.sum_filter (s := s) P f

theorem prod_filter_eq_prod_ite {α β : Type} [CommMonoid β]
    {P : α → Prop} {instDec : DecidablePred P} {s : Finset α} {f : α → β} :
    (∏ x ∈ @Finset.filter α P instDec s, f x) =
      ∏ x ∈ s, @ite _ (P x) (instDec x) (f x) 1 :=
  Finset.prod_filter (s := s) P f

/-! ### Section 2: Shape Parameters, `peelWords`, and `getCum4` = `ChainMask.lookup` -/

theorem shapeOf_cases {u b : ℕ} (hu : u = 16 ∨ u = 32) (hb : b < 11) :
    (shapeOf u b = 0 ∨ shapeOf u b = 1 ∨ shapeOf u b = 2 ∨
      shapeOf u b = 4 ∨ shapeOf u b = 5) ∧
    (shapeOf u b = 0 ↔ b = 0) ∧
    shapeRadix (shapeOf u b) = Paths.radix b ∧
    shapeCap (shapeOf u b) = Paths.cap b ∧
    shapeWord (shapeOf u b) = Paths.lookup b ∧
    shapeStart (shapeOf u b) = Reentry.starts u b := by
  rcases hu with rfl | rfl <;> interval_cases b <;>
    simp [shapeOf, shapeRadix, shapeCap, shapeWord, shapeStart,
      Paths.radix, Paths.cap, Paths.lookup, Reentry.starts]

theorem peelWords_eq_map : ∀ (n val : ℕ),
    peelWords val n = (List.range n).map (_root_.Alias29.Alphabet.word val)
  | 0, _ => rfl
  | n + 1, val => by
      rw [peelWords, peelWords_eq_map n (val >>> 16), List.range_succ_eq_map,
        List.map_cons, List.map_map]
      have h0 : (val &&& 0xffff) = _root_.Alias29.Alphabet.word val 0 := by
        have hm : (0xffff : ℕ) = 2 ^ 16 - 1 := by norm_num
        rw [hm, Nat.and_two_pow_sub_one_eq_mod]
        unfold _root_.Alias29.Alphabet.word
        norm_num
      have hstep : (_root_.Alias29.Alphabet.word (val >>> 16)) =
          (_root_.Alias29.Alphabet.word val ∘ Nat.succ) := by
        funext i
        rw [Nat.shiftRight_eq_div_pow]
        unfold _root_.Alias29.Alphabet.word
        change ((val / 2 ^ 16) / 2 ^ (16 * i)) % 65536 = (val / 2 ^ (16 * (i + 1))) % 65536
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 16 + 16 * i = 16 * (i + 1) by omega]
      rw [h0, hstep]

theorem shift_and_15_eq_digit (w k : ℕ) :
    ((w >>> (4 * k)) &&& 15) = _root_.Alias29.Alphabet.digit w k := by
  have h15 : (15 : ℕ) = 2 ^ 4 - 1 := by norm_num
  rw [Nat.shiftRight_eq_div_pow, h15, Nat.and_two_pow_sub_one_eq_mod, pow_mul]
  try rfl

theorem eval_addList_getD {α : Type} (addSub : α → α → α)
    (eval : Option α → ℕ) (h0 : eval none = 0)
    (hadd : ∀ a b, eval (addOpt addSub a b) = eval a + eval b) :
    ∀ (l1 l2 : List (Option α)) (x : ℕ),
      eval ((addList (addOpt addSub) l1 l2).getD x none) =
        eval (l1.getD x none) + eval (l2.getD x none)
  | [], l2, x => by simp [addList, h0]
  | a :: as, [], x => by simp [addList, h0]
  | a :: as, b :: bs, 0 => hadd a b
  | a :: as, b :: bs, x + 1 => eval_addList_getD addSub eval h0 hadd as bs x

theorem getCumStep_addOpt {α : Type} (addSub : α → α → α)
    (eval : Option α → ℕ) (h0 : eval none = 0)
    (hadd : ∀ a b, eval (addOpt addSub a b) = eval a + eval b)
    (x : ℕ) (t1 t2 : Option (List (Option α))) :
    getCumStep eval (addOpt (addList (addOpt addSub)) t1 t2) x =
      getCumStep eval t1 x + getCumStep eval t2 x := by
  cases t1 with
  | none =>
      cases t2 <;> simp [addOpt, getCumStep]
  | some l1 =>
      cases t2 with
      | none => simp [addOpt, getCumStep]
      | some l2 => exact eval_addList_getD addSub eval h0 hadd l1 l2 x

theorem eval_scanCum_getD {α : Type} (addSub : α → α → α)
    (eval : Option α → ℕ) (h0 : eval none = 0)
    (hadd : ∀ a b, eval (addOpt addSub a b) = eval a + eval b) :
    ∀ (subs : List (Option α)) (acc : Option α) {x : ℕ}, x ≤ subs.length →
      eval ((scanCum addSub acc subs).getD x none) =
        eval acc + ((subs.take x).map eval).sum
  | [], acc, x, hx => by
      have hx0 : x = 0 := by simpa using hx
      subst hx0
      simp [scanCum]
  | s :: ss, acc, 0, _ => by simp [scanCum]
  | s :: ss, acc, x + 1, hx => by
      have hxs : x ≤ ss.length := Nat.le_of_succ_le_succ hx
      change eval ((scanCum addSub (addOpt addSub acc s) ss).getD x none) = _
      rw [eval_scanCum_getD addSub eval h0 hadd ss (addOpt addSub acc s) hxs,
        hadd acc s, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem sum_range_indicator (x v₀ : ℕ) (b : Bool) :
    ((List.range x).map (fun v => if (v₀ == v) && b then (1 : ℕ) else 0)).sum =
      if decide (v₀ < x) && b then 1 else 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton]
      cases b
      · simp
      · by_cases hlt : v₀ < x
        · have h1 : v₀ < x + 1 := by omega
          have h2 : v₀ ≠ x := by omega
          simp [hlt, h1, h2]
        · by_cases heq : v₀ = x
          · subst heq
            simp
          · have h1 : ¬ v₀ < x + 1 := by omega
            simp [hlt, h1, heq]

theorem sum_range_bucket_filter (f : ℕ → ℕ) (p : ℕ → Bool) (x : ℕ) :
    ∀ (ws : List ℕ),
      ((List.range x).map (fun v =>
        (((ws.filter fun w => f w == v).filter p).length))).sum =
      (ws.filter fun w => decide (f w < x) && p w).length
  | [] => by simp
  | w :: ws => by
      have hhead : ∀ v : ℕ,
          ((((w :: ws).filter fun u => f u == v).filter p).length) =
            (if (f w == v) && p w then 1 else 0) +
              (((ws.filter fun u => f u == v).filter p).length) := by
        intro v
        by_cases hfv : (f w == v) = true
        · rw [List.filter_cons_of_pos (p := fun u => f u == v) hfv]
          by_cases hpw : p w = true
          · rw [List.filter_cons_of_pos (p := p) hpw, hfv, hpw]; simp [Nat.add_comm]
          · have hpf : p w = false := Bool.eq_false_iff.mpr hpw
            rw [List.filter_cons_of_neg (p := p) hpw, hfv, hpf]; simp
        · have hff : (f w == v) = false := Bool.eq_false_iff.mpr hfv
          rw [List.filter_cons_of_neg (p := fun u => f u == v) hfv, hff]; simp
      have hmap : ((List.range x).map (fun v =>
          ((((w :: ws).filter fun u => f u == v).filter p).length))).sum =
          ((List.range x).map (fun v => if (f w == v) && p w then 1 else 0)).sum +
          ((List.range x).map (fun v =>
            (((ws.filter fun u => f u == v).filter p).length))).sum := by
        simp_rw [hhead]
        induction (List.range x) with
        | nil => rfl
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons, iha]
            omega
      rw [hmap, sum_range_indicator x (f w) (p w), sum_range_bucket_filter f p x ws]
      by_cases hcond : (decide (f w < x) && p w) = true
      · rw [if_pos hcond, List.filter_cons_of_pos (p := fun w => decide (f w < x) && p w) hcond,
          List.length_cons]
        omega
      · rw [if_neg hcond, List.filter_cons_of_neg (p := fun w => decide (f w < x) && p w) hcond,
          Nat.zero_add]

theorem getCumStep_buildCumStep {α : Type} (cap shift : ℕ)
    (buildSub : List ℕ → Option α) (addSub : α → α → α)
    (eval : Option α → ℕ) (p : ℕ → Bool)
    (h0 : eval none = 0)
    (hadd : ∀ a b, eval (addOpt addSub a b) = eval a + eval b)
    (hsub : ∀ ws', eval (buildSub ws') = (ws'.filter p).length)
    (ws : List ℕ) {x : ℕ} (hx : x ≤ cap + 1) :
    getCumStep eval (buildCumStep cap shift buildSub addSub ws) x =
      (ws.filter fun w => decide (((w >>> shift) &&& 15) < x) && p w).length := by
  unfold buildCumStep
  by_cases hemp : ws.isEmpty = true
  · rw [if_pos hemp]
    have hnil : ws = [] := List.isEmpty_iff.mp hemp
    subst hnil
    try rfl
  · rw [if_neg hemp]
    let subs := (List.range (cap + 1)).map fun v =>
      buildSub (ws.filter fun w => ((w >>> shift) &&& 15) == v)
    have hlen : x ≤ subs.length := by
      rw [show subs.length = cap + 1 by simp [subs]]
      exact hx
    change eval ((scanCum addSub none subs).getD x none) = _
    rw [eval_scanCum_getD addSub eval h0 hadd subs none hlen, h0, Nat.zero_add]
    have htake : (subs.take x).map eval =
        (List.range x).map (fun v =>
          (((ws.filter fun w => ((w >>> shift) &&& 15) == v).filter p).length)) := by
      change (((List.range (cap + 1)).map _).take x).map eval = _
      rw [← List.map_take, List.take_range, Nat.min_eq_left hx, List.map_map]
      exact List.map_congr_left fun v _ => hsub _
    rw [htake]
    exact sum_range_bucket_filter (fun w => (w >>> shift) &&& 15) p x ws

theorem getCum0_addOpt (a b : Option ℕ) :
    getCum0 (addOpt (· + ·) a b) = getCum0 a + getCum0 b := by
  cases a <;> cases b <;> simp [addOpt, getCum0]

theorem getCum0_buildCum0 (ws : List ℕ) :
    getCum0 (buildCum0 ws) = (ws.filter fun _ => true).length := by
  unfold buildCum0
  by_cases h : ws.isEmpty = true
  · rw [if_pos h, List.isEmpty_iff.mp h]; rfl
  · rw [if_neg h, List.filter_eq_self.mpr (fun _ _ => rfl)]; rfl

theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩,
    fun ⟨h0, h1, h2, h3⟩ i => by fin_cases i <;> assumption⟩

theorem getCum4_buildCum4_eq (cap : ℕ) (ws : List ℕ)
    {x0 x1 x2 x3 : ℕ} (h0 : x0 ≤ cap + 1) (h1 : x1 ≤ cap + 1)
    (h2 : x2 ≤ cap + 1) (h3 : x3 ≤ cap + 1) :
    getCum4 (buildCum4 cap ws) x0 x1 x2 x3 =
      (ws.filter fun w =>
        decide (_root_.Alias29.Alphabet.digit w 0 < x0) &&
        (decide (_root_.Alias29.Alphabet.digit w 1 < x1) &&
         (decide (_root_.Alias29.Alphabet.digit w 2 < x2) &&
          (decide (_root_.Alias29.Alphabet.digit w 3 < x3) && true)))).length := by
  let ev3 (t3 : Option Cum1) : ℕ := getCumStep getCum0 t3 x3
  let ev2 (t2 : Option Cum2) : ℕ := getCumStep ev3 t2 x2
  let ev1 (t1 : Option Cum3) : ℕ := getCumStep ev2 t1 x1
  have hL3 : ∀ ws', ev3 (buildCumL3 cap ws') =
      (ws'.filter fun w => decide (((w >>> 12) &&& 15) < x3) && true).length :=
    fun ws' => getCumStep_buildCumStep cap 12 buildCum0 (· + ·) getCum0 (fun _ => true)
      rfl getCum0_addOpt getCum0_buildCum0 ws' h3
  have hL3_add : ∀ a b, ev3 (addOpt addCum1 a b) = ev3 a + ev3 b :=
    getCumStep_addOpt (· + ·) getCum0 rfl getCum0_addOpt x3
  have hL2 : ∀ ws', ev2 (buildCumL2 cap ws') =
      (ws'.filter fun w =>
        decide (((w >>> 8) &&& 15) < x2) &&
          (decide (((w >>> 12) &&& 15) < x3) && true)).length :=
    fun ws' => getCumStep_buildCumStep cap 8 (buildCumL3 cap) addCum1 ev3 _
      rfl hL3_add hL3 ws' h2
  have hL2_add : ∀ a b, ev2 (addOpt addCum2 a b) = ev2 a + ev2 b :=
    getCumStep_addOpt addCum1 ev3 rfl hL3_add x2
  have hL1 : ∀ ws', ev1 (buildCumL1 cap ws') =
      (ws'.filter fun w =>
        decide (((w >>> 4) &&& 15) < x1) &&
          (decide (((w >>> 8) &&& 15) < x2) &&
            (decide (((w >>> 12) &&& 15) < x3) && true))).length :=
    fun ws' => getCumStep_buildCumStep cap 4 (buildCumL2 cap) addCum2 ev2 _
      rfl hL2_add hL2 ws' h1
  have hL1_add : ∀ a b, ev1 (addOpt addCum3 a b) = ev1 a + ev1 b :=
    getCumStep_addOpt addCum2 ev2 rfl hL2_add x1
  have hL0 := getCumStep_buildCumStep cap 0 (buildCumL1 cap) addCum3 ev1 _
    rfl hL1_add hL1 ws h0
  change getCumStep ev1 (buildCum4 cap ws) x0 = _
  rw [buildCum4, hL0]
  congr 1
  refine List.filter_congr fun w _ => ?_
  have d0 := shift_and_15_eq_digit w 0
  have d1 := shift_and_15_eq_digit w 1
  have d2 := shift_and_15_eq_digit w 2
  have d3 := shift_and_15_eq_digit w 3
  simp only [Nat.mul_zero, show 4 * 1 = 4 by rfl, show 4 * 2 = 8 by rfl,
    show 4 * 3 = 12 by rfl] at d0 d1 d2 d3
  rw [d0, d1, d2, d3]

theorem map_range_filter_length (N : ℕ) (g : ℕ → ℕ) (q : ℕ → Bool) :
    (((List.range N).map g).filter q).length =
      (Finset.univ.filter fun z : Fin N => q (g z.val) = true).card := by
  have hfin : List.range N = (List.finRange N).map Fin.val :=
    (List.map_coe_finRange_eq_range (n := N)).symm
  rw [hfin, List.map_map, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1
  ext z
  simp [List.mem_filter, List.mem_finRange]

theorem getCum4_eq_lookup (b : ℕ)
    {x0 x1 x2 x3 : ℕ} (h0 : x0 ≤ Paths.cap b + 1) (h1 : x1 ≤ Paths.cap b + 1)
    (h2 : x2 ≤ Paths.cap b + 1) (h3 : x3 ≤ Paths.cap b + 1) :
    getCum4 (buildCum4 (Paths.cap b) (peelWords (Paths.lookup b) (Paths.radix b)))
        x0 x1 x2 x3 =
      Uniform2754.ChainMask.lookup (Paths.cap b) (Paths.vec b) Finset.univ
        (Paths.tuple4 x0 x1 x2 x3) := by
  rw [peelWords_eq_map, getCum4_buildCum4_eq (Paths.cap b) _ h0 h1 h2 h3,
    map_range_filter_length,
    Uniform2754.ChainMask.lookup_eq (Paths.cap b) (Paths.vec b)
      (fun z i => Paths.bounded b z _)]
  unfold Uniform2754.ChainMask.count
  refine congrArg Finset.card (filter_congr_iff fun z _ => ?_)
  have hv : ∀ i : Fin 4,
      Paths.vec b z i =
        _root_.Alias29.Alphabet.digit
          (_root_.Alias29.Alphabet.word (Paths.lookup b) z.val) i.val := by
    intro i
    unfold Paths.vec Paths.digitAt
    have hmod : (4 * b + i.val) % 4 = i.val := by have := i.isLt; omega
    rw [hmod]
  simp only [Finset.mem_univ, forall_true_left, forall_fin_four,
    hv 0, hv 1, hv 2, hv 3, Paths.tuple4,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem lookup_interval_eq_getCum4 (b lo hi : ℕ)
    {x0 x1 x2 x3 : ℕ} (h0 : x0 ≤ Paths.cap b + 1) (h1 : x1 ≤ Paths.cap b + 1)
    (h2 : x2 ≤ Paths.cap b + 1) (h3 : x3 ≤ Paths.cap b + 1) :
    let T := Paths.cap b + 1
    let ct := buildCum4 (Paths.cap b) (peelWords (Paths.lookup b) (Paths.radix b))
    Uniform2754.ChainMask.lookup (Paths.cap b) (Paths.vec b)
        (Finset.univ.filter fun i : Fin 4 => lo ≤ i.val ∧ i.val < hi)
        (Paths.tuple4 x0 x1 x2 x3) =
      getCum4 ct
        (if lo ≤ 0 ∧ 0 < hi then x0 else T)
        (if lo ≤ 1 ∧ 1 < hi then x1 else T)
        (if lo ≤ 2 ∧ 2 < hi then x2 else T)
        (if lo ≤ 3 ∧ 3 < hi then x3 else T) := by
  have hc0 : (if lo ≤ 0 ∧ 0 < hi then x0 else Paths.cap b + 1) ≤ Paths.cap b + 1 := by
    split_ifs; exact h0; exact le_rfl
  have hc1 : (if lo ≤ 1 ∧ 1 < hi then x1 else Paths.cap b + 1) ≤ Paths.cap b + 1 := by
    split_ifs; exact h1; exact le_rfl
  have hc2 : (if lo ≤ 2 ∧ 2 < hi then x2 else Paths.cap b + 1) ≤ Paths.cap b + 1 := by
    split_ifs; exact h2; exact le_rfl
  have hc3 : (if lo ≤ 3 ∧ 3 < hi then x3 else Paths.cap b + 1) ≤ Paths.cap b + 1 := by
    split_ifs; exact h3; exact le_rfl
  intro T ct
  simp only [T, ct]
  rw [getCum4_eq_lookup b hc0 hc1 hc2 hc3,
    Uniform2754.ChainMask.lookup_eq (Paths.cap b) (Paths.vec b)
      (fun z i => Paths.bounded b z _),
    Uniform2754.ChainMask.lookup_eq (Paths.cap b) (Paths.vec b)
      (fun z i => Paths.bounded b z _)]
  unfold Uniform2754.ChainMask.count
  refine congrArg Finset.card (filter_congr_iff fun z _ => ?_)
  simp only [mem_filter_iff, Finset.mem_univ, true_and, forall_fin_four, Paths.tuple4]
  have hb0 : Paths.vec b z 0 < Paths.cap b + 1 := Nat.lt_succ_of_le (Paths.bounded b z _)
  have hb1 : Paths.vec b z 1 < Paths.cap b + 1 := Nat.lt_succ_of_le (Paths.bounded b z _)
  have hb2 : Paths.vec b z 2 < Paths.cap b + 1 := Nat.lt_succ_of_le (Paths.bounded b z _)
  have hb3 : Paths.vec b z 3 < Paths.cap b + 1 := Nat.lt_succ_of_le (Paths.bounded b z _)
  change ((lo ≤ 0 ∧ 0 < hi → Paths.vec b z 0 < x0) ∧
      (lo ≤ 1 ∧ 1 < hi → Paths.vec b z 1 < x1) ∧
      (lo ≤ 2 ∧ 2 < hi → Paths.vec b z 2 < x2) ∧
      (lo ≤ 3 ∧ 3 < hi → Paths.vec b z 3 < x3)) ↔ _
  have key : ∀ (c : Prop) [Decidable c] (v x : ℕ), v < Paths.cap b + 1 →
      ((c → v < x) ↔ v < if c then x else Paths.cap b + 1) := by
    intro c _ v x hv
    by_cases hc : c <;> simp [hc, hv]
  have k0 := key (lo ≤ 0 ∧ 0 < hi) (Paths.vec b z 0) x0 hb0
  have k1 := key (lo ≤ 1 ∧ 1 < hi) (Paths.vec b z 1) x1 hb1
  have k2 := key (lo ≤ 2 ∧ 2 < hi) (Paths.vec b z 2) x2 hb2
  have k3 := key (lo ≤ 3 ∧ 3 < hi) (Paths.vec b z 3) x3 hb3
  constructor
  · rintro ⟨a0, a1, a2, a3⟩
    exact ⟨fun _ => k0.mp a0, fun _ => k1.mp a1, fun _ => k2.mp a2, fun _ => k3.mp a3⟩
  · rintro ⟨a0, a1, a2, a3⟩
    exact ⟨k0.mpr (a0 trivial), k1.mpr (a1 trivial), k2.mpr (a2 trivial), k3.mpr (a3 trivial)⟩

theorem getCum4_top_eq_radix (b : ℕ) :
    getCum4 (buildCum4 (Paths.cap b) (peelWords (Paths.lookup b) (Paths.radix b)))
      (Paths.cap b + 1) (Paths.cap b + 1) (Paths.cap b + 1) (Paths.cap b + 1) =
    Paths.radix b := by
  have h := lookup_interval_eq_getCum4 b 0 0 (x0 := 0) (x1 := 0) (x2 := 0) (x3 := 0)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  change Uniform2754.ChainMask.lookup _ _ _ _ = _ at h
  simp only [Nat.lt_irrefl, Nat.not_lt_zero, and_false, ite_false, ↓reduceIte] at h
  rw [← h,
    Uniform2754.ChainMask.lookup_eq (Paths.cap b) (Paths.vec b)
      (fun z i => Paths.bounded b z _)]
  unfold Uniform2754.ChainMask.count
  simp

/-! ### Section 4: `PolyAB` Semantics, `slotPolysCorner`, 8-Mask Inclusion-Exclusion, and `accumCorners` -/

/-- Exact evaluation of sparse `(16 * a + b, coeff)` polynomial at key `ab`. -/
def evalPolyAB (p : PolyAB) (ab : ℕ) : ℤ :=
  ((p.filter fun kv => kv.1 == ab).map Prod.snd).sum

theorem evalPolyAB_nil (ab : ℕ) : evalPolyAB [] ab = 0 := rfl

theorem evalPolyAB_cons (k : ℕ) (v : ℤ) (ps : PolyAB) (ab : ℕ) :
    evalPolyAB ((k, v) :: ps) ab = (if k = ab then v else 0) + evalPolyAB ps ab := by
  unfold evalPolyAB
  by_cases h : k = ab
  · subst h; simp
  · have hne : (k == ab) = false := beq_eq_false_iff_ne.mpr h
    simp [h, hne]

theorem evalPolyAB_append (p q : PolyAB) (ab : ℕ) :
    evalPolyAB (p ++ q) ab = evalPolyAB p ab + evalPolyAB q ab := by
  unfold evalPolyAB
  rw [List.filter_append, List.map_append, List.sum_append]

theorem evalPolyAB_mergeAddFuel :
    ∀ (fuel : ℕ) (p q : PolyAB) (ab : ℕ),
      evalPolyAB (mergeAddFuel fuel p q) ab = evalPolyAB p ab + evalPolyAB q ab
  | 0, p, q, ab => evalPolyAB_append p q ab
  | _ + 1, [], q, ab => by simp [mergeAddFuel, evalPolyAB_nil]
  | _ + 1, (ka, va) :: ps, [], ab => by simp [mergeAddFuel, evalPolyAB_nil]
  | fuel + 1, (ka, va) :: ps, (kb, vb) :: qs, ab => by
      unfold mergeAddFuel
      by_cases h1 : ka < kb
      · rw [if_pos h1, evalPolyAB_cons, evalPolyAB_mergeAddFuel fuel ps ((kb, vb) :: qs) ab,
          evalPolyAB_cons ka va ps ab]
        try ring
      · rw [if_neg h1]
        by_cases h2 : kb < ka
        · rw [if_pos h2, evalPolyAB_cons, evalPolyAB_mergeAddFuel fuel ((ka, va) :: ps) qs ab,
            evalPolyAB_cons kb vb qs ab]
          try ring
        · rw [if_neg h2]
          have hkeq : ka = kb := by omega
          subst hkeq
          by_cases hs0 : (va + vb == 0) = true
          · rw [if_pos hs0, evalPolyAB_mergeAddFuel fuel ps qs ab,
              evalPolyAB_cons ka va ps ab, evalPolyAB_cons ka vb qs ab]
            have hv0 : va + vb = 0 := beq_iff_eq.mp hs0
            by_cases hka : ka = ab
            · rw [if_pos hka, if_pos hka]; linarith
            · rw [if_neg hka, if_neg hka]; ring
          · rw [if_neg hs0, evalPolyAB_cons, evalPolyAB_mergeAddFuel fuel ps qs ab,
              evalPolyAB_cons ka va ps ab, evalPolyAB_cons ka vb qs ab]
            by_cases hka : ka = ab
            · rw [if_pos hka, if_pos hka, if_pos hka]; ring
            · rw [if_neg hka, if_neg hka, if_neg hka]; ring

theorem evalPolyAB_mergeAddPoly (p q : PolyAB) (ab : ℕ) :
    evalPolyAB (mergeAddPoly p q) ab = evalPolyAB p ab + evalPolyAB q ab :=
  evalPolyAB_mergeAddFuel (p.length + q.length) p q ab

theorem evalPolyAB_scalePoly (c : ℤ) (p : PolyAB) (ab : ℕ) :
    evalPolyAB (scalePoly c p) ab = c * evalPolyAB p ab := by
  unfold scalePoly
  by_cases hc : (c == 0) = true
  · rw [if_pos hc, beq_iff_eq.mp hc, zero_mul]; rfl
  · rw [if_neg hc]
    induction p with
    | nil => simp [evalPolyAB_nil]
    | cons kv ps ih =>
        rcases kv with ⟨k, v⟩
        rw [List.map_cons, evalPolyAB_cons, evalPolyAB_cons, ih]
        by_cases hk : k = ab <;> simp [hk] <;> ring

theorem evalPolyAB_shiftScalePoly (d : ℕ) (c : ℤ) (p : PolyAB) (ab : ℕ) :
    evalPolyAB (shiftScalePoly d c p) ab =
      if d ≤ ab then c * evalPolyAB p (ab - d) else 0 := by
  unfold shiftScalePoly
  by_cases hc : (c == 0) = true
  · rw [if_pos hc, beq_iff_eq.mp hc]; split_ifs <;> simp [evalPolyAB_nil]
  · rw [if_neg hc]
    induction p with
    | nil => split_ifs <;> simp [evalPolyAB_nil]
    | cons kv ps ih =>
        rcases kv with ⟨k, v⟩
        rw [List.map_cons, evalPolyAB_cons, ih]
        by_cases hd : d ≤ ab
        · rw [if_pos hd, if_pos hd, evalPolyAB_cons]
          by_cases hk : k + d = ab
          · have hk' : k = ab - d := by omega
            rw [if_pos hk, if_pos hk']; ring
          · have hk' : k ≠ ab - d := by omega
            rw [if_neg hk, if_neg hk']; ring
        · rw [if_neg hd, if_neg hd, if_neg (by omega : k + d ≠ ab), zero_add]

theorem evalPolyAB_mulTri (p : PolyAB) (c10 c01 c00 : ℤ) (ab : ℕ) :
    evalPolyAB (mulTri p c10 c01 c00) ab =
      c00 * evalPolyAB p ab +
        (if 1 ≤ ab then c01 * evalPolyAB p (ab - 1) else 0) +
        (if 16 ≤ ab then c10 * evalPolyAB p (ab - 16) else 0) := by
  unfold mulTri
  rw [evalPolyAB_mergeAddPoly, evalPolyAB_mergeAddPoly,
    evalPolyAB_scalePoly, evalPolyAB_shiftScalePoly, evalPolyAB_shiftScalePoly]

theorem evalPolyAB_filterActiveAB (km : ℕ) (sgn : ℤ) (p : PolyAB) (ab : ℕ) :
    evalPolyAB (filterActiveAB km sgn p) ab =
      if (ab >>> 4) + (ab &&& 15) < km then sgn * evalPolyAB p ab else 0 := by
  unfold filterActiveAB
  induction p with
  | nil => split_ifs <;> simp [evalPolyAB_nil]
  | cons kv ps ih =>
      rcases kv with ⟨k, v⟩
      simp only [List.foldr_cons]
      by_cases hkm : (k >>> 4) + (k &&& 15) < km
      · rw [if_pos hkm, evalPolyAB_cons, ih, evalPolyAB_cons]
        by_cases hk : k = ab
        · subst hk
          simp only [if_pos hkm, if_true]
          ring
        · simp only [if_neg hk, zero_add]
      · rw [if_neg hkm, ih, evalPolyAB_cons]
        by_cases hk : k = ab
        · subst hk
          simp only [if_neg hkm]
        · simp only [if_neg hk, zero_add]

theorem evalPolyAB_combineRolePoly (rRaw : ℕ) (b0 b1 b2 b3 b4 : PolyAB) (ab : ℕ) :
    evalPolyAB (combineRolePoly rRaw b0 b1 b2 b3 b4) ab =
      if rRaw = 0 then evalPolyAB b0 ab
      else
        let (w0, w1, w2, w3) := roleRates rRaw
        (w0 : ℤ) * evalPolyAB b1 ab + (w1 : ℤ) * evalPolyAB b2 ab +
          (w2 : ℤ) * evalPolyAB b3 ab + (w3 : ℤ) * evalPolyAB b4 ab := by
  unfold combineRolePoly
  by_cases hr : rRaw = 0
  · subst hr; simp
  · have hrb : (rRaw == 0) = false := beq_eq_false_iff_ne.mpr hr
    rw [if_neg (by simpa [hrb]), if_neg hr]
    simp only [evalPolyAB_mergeAddPoly, evalPolyAB_scalePoly]
    ring

/-- Strict key sorting and exit-degree invariant `(a + b ≤ deg)` on `PolyAB`. -/
def PolyDeg (deg : ℕ) (p : PolyAB) : Prop :=
  p.Pairwise (·.1 < ·.1) ∧ ∀ kv ∈ p, (kv.1 >>> 4) + (kv.1 &&& 15) ≤ deg

theorem nibble_decomp (n : ℕ) : 16 * (n >>> 4) + (n &&& 15) = n ∧ (n &&& 15) < 16 := by
  have h1 : n >>> 4 = n / 16 := by rw [Nat.shiftRight_eq_div_pow]
  have h2 : n &&& 15 = n % 16 := by
    have h15 : (15 : ℕ) = 2 ^ 4 - 1 := by norm_num
    rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, h2]
  exact ⟨Nat.div_add_mod n 16, Nat.mod_lt n (by norm_num)⟩

theorem nibble_of_pair {a b : ℕ} (hb : b < 16) :
    ((16 * a + b) >>> 4) = a ∧ ((16 * a + b) &&& 15) = b := by
  have h1 : (16 * a + b) >>> 4 = (16 * a + b) / 16 := by
    rw [Nat.shiftRight_eq_div_pow]
  have h2 : (16 * a + b) &&& 15 = (16 * a + b) % 16 := by
    have h15 : (15 : ℕ) = 2 ^ 4 - 1 := by norm_num
    rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, h2]
  omega

theorem polyDeg_nil (deg : ℕ) : PolyDeg deg [] :=
  ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim⟩

theorem polyDeg_unit : PolyDeg 0 [(0, 1)] := by
  refine ⟨List.pairwise_singleton _ _, fun kv hkv => ?_⟩
  rcases List.mem_singleton.mp hkv with rfl
  norm_num

theorem polyDeg_mono {d1 d2 : ℕ} (hle : d1 ≤ d2) {p : PolyAB} (hp : PolyDeg d1 p) :
    PolyDeg d2 p :=
  ⟨hp.1, fun kv hkv => (hp.2 kv hkv).trans hle⟩

theorem evalPolyAB_eq_zero_of_gt {deg : ℕ} {p : PolyAB} (hp : PolyDeg deg p)
    {ab : ℕ} (hgt : deg < (ab >>> 4) + (ab &&& 15)) :
    evalPolyAB p ab = 0 := by
  unfold evalPolyAB
  have hemp : p.filter (fun kv => kv.1 == ab) = [] := by
    rw [List.filter_eq_nil_iff]
    intro kv hkv heq
    have hle := hp.2 kv hkv
    rw [beq_iff_eq.mp heq] at hle
    omega
  rw [hemp]
  try rfl

theorem mergeAddFuel_sorted_keys :
    ∀ (fuel : ℕ) (p q : PolyAB),
      p.length + q.length ≤ fuel →
      p.Pairwise (·.1 < ·.1) → q.Pairwise (·.1 < ·.1) →
      (mergeAddFuel fuel p q).Pairwise (·.1 < ·.1) ∧
        ∀ kv ∈ mergeAddFuel fuel p q,
          (∃ u ∈ p, u.1 = kv.1) ∨ (∃ v ∈ q, v.1 = kv.1)
  | f, [], q, _, _, hq =>
      ⟨by cases f <;> simpa [mergeAddFuel] using hq,
       fun kv hkv => Or.inr ⟨kv, by cases f <;> simpa [mergeAddFuel] using hkv, rfl⟩⟩
  | f, (ka, va) :: ps, [], _, hp, _ =>
      ⟨by cases f <;> simpa [mergeAddFuel] using hp,
       fun kv hkv => Or.inl ⟨kv, by cases f <;> simpa [mergeAddFuel] using hkv, rfl⟩⟩
  | 0, (_ :: _), (_ :: _), hlen, _, _ => by simp at hlen
  | fuel + 1, (ka, va) :: ps, (kb, vb) :: qs, hlen, hp, hq => by
      obtain ⟨hps_lt, hps_pw⟩ := List.pairwise_cons.mp hp
      obtain ⟨hqs_lt, hqs_pw⟩ := List.pairwise_cons.mp hq
      unfold mergeAddFuel
      by_cases h1 : ka < kb
      · rw [if_pos h1]
        have hfl : ps.length + ((kb, vb) :: qs).length ≤ fuel := by
          simp only [List.length_cons] at hlen ⊢; omega
        obtain ⟨hpw_r, hmem_r⟩ := mergeAddFuel_sorted_keys fuel ps ((kb, vb) :: qs) hfl hps_pw hq
        refine ⟨List.pairwise_cons.mpr ⟨fun kv hkv => ?_, hpw_r⟩, fun kv hkv => ?_⟩
        · rcases hmem_r kv hkv with ⟨u, hu, heq⟩ | ⟨v, hv, heq⟩
          · rw [← heq]; exact hps_lt u hu
          · rw [← heq]
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact h1
            · exact lt_trans h1 (hqs_lt v hv')
        · rcases List.mem_cons.mp hkv with rfl | hkv'
          · exact Or.inl ⟨(ka, va), List.mem_cons_self .., rfl⟩
          · rcases hmem_r kv hkv' with ⟨u, hu, heq⟩ | ⟨v, hv, heq⟩
            · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, heq⟩
            · exact Or.inr ⟨v, hv, heq⟩
      · rw [if_neg h1]
        by_cases h2 : kb < ka
        · rw [if_pos h2]
          have hfl : ((ka, va) :: ps).length + qs.length ≤ fuel := by
            simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨hpw_r, hmem_r⟩ := mergeAddFuel_sorted_keys fuel ((ka, va) :: ps) qs hfl hp hqs_pw
          refine ⟨List.pairwise_cons.mpr ⟨fun kv hkv => ?_, hpw_r⟩, fun kv hkv => ?_⟩
          · rcases hmem_r kv hkv with ⟨u, hu, heq⟩ | ⟨v, hv, heq⟩
            · rw [← heq]
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact h2
              · exact lt_trans h2 (hps_lt u hu')
            · rw [← heq]; exact hqs_lt v hv
          · rcases List.mem_cons.mp hkv with rfl | hkv'
            · exact Or.inr ⟨(kb, vb), List.mem_cons_self .., rfl⟩
            · rcases hmem_r kv hkv' with ⟨u, hu, heq⟩ | ⟨v, hv, heq⟩
              · exact Or.inl ⟨u, hu, heq⟩
              · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, heq⟩
        · rw [if_neg h2]
          have hkeq : ka = kb := by omega
          have hfl : ps.length + qs.length ≤ fuel := by
            simp only [List.length_cons] at hlen; omega
          obtain ⟨hpw_r, hmem_r⟩ := mergeAddFuel_sorted_keys fuel ps qs hfl hps_pw hqs_pw
          by_cases hs0 : (va + vb == 0) = true
          · rw [if_pos hs0]
            refine ⟨hpw_r, fun kv hkv => ?_⟩
            rcases hmem_r kv hkv with ⟨u, hu, heq⟩ | ⟨v, hv, heq⟩
            · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, heq⟩
            · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, heq⟩
          · rw [if_neg hs0]
            refine ⟨List.pairwise_cons.mpr ⟨fun kv hkv => ?_, hpw_r⟩, fun kv hkv => ?_⟩
            · rcases hmem_r kv hkv with ⟨u, hu, heq⟩ | ⟨v, hv, heq⟩
              · rw [← heq]; exact hps_lt u hu
              · rw [← heq, hkeq]; exact hqs_lt v hv
            · rcases List.mem_cons.mp hkv with rfl | hkv'
              · exact Or.inl ⟨(ka, va), List.mem_cons_self .., rfl⟩
              · rcases hmem_r kv hkv' with ⟨u, hu, heq⟩ | ⟨v, hv, heq⟩
                · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, heq⟩
                · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, heq⟩

theorem polyDeg_mergeAddPoly {deg : ℕ} {p q : PolyAB}
    (hp : PolyDeg deg p) (hq : PolyDeg deg q) :
    PolyDeg deg (mergeAddPoly p q) := by
  obtain ⟨hpw, hmem⟩ := mergeAddFuel_sorted_keys (p.length + q.length) p q le_rfl hp.1 hq.1
  refine ⟨hpw, fun kv hkv => ?_⟩
  rcases hmem kv hkv with ⟨u, hu, heq⟩ | ⟨v, hv, heq⟩
  · rw [← heq]; exact hp.2 u hu
  · rw [← heq]; exact hq.2 v hv

theorem polyDeg_scalePoly {deg : ℕ} (c : ℤ) {p : PolyAB} (hp : PolyDeg deg p) :
    PolyDeg deg (scalePoly c p) := by
  unfold scalePoly
  by_cases hc : (c == 0) = true
  · rw [if_pos hc]; exact polyDeg_nil deg
  · rw [if_neg hc]
    refine ⟨List.Pairwise.map (fun kv : ℕ × ℤ => (kv.1, kv.2 * c)) (fun _ _ h => h) hp.1,
      fun kv hkv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hkv
    exact hp.2 u hu

theorem polyDeg_shiftScalePoly_1 {deg : ℕ} (hd : deg + 1 ≤ 15) (c : ℤ)
    {p : PolyAB} (hp : PolyDeg deg p) :
    PolyDeg (deg + 1) (shiftScalePoly 1 c p) := by
  unfold shiftScalePoly
  by_cases hc : (c == 0) = true
  · rw [if_pos hc]; exact polyDeg_nil (deg + 1)
  · rw [if_neg hc]
    refine ⟨List.Pairwise.map (fun kv : ℕ × ℤ => (kv.1 + 1, kv.2 * c))
      (fun _ _ h => Nat.add_lt_add_right h 1) hp.1, fun kv hkv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hkv
    have hub := hp.2 u hu
    obtain ⟨hdec, _⟩ := nibble_decomp u.1
    have hb15 : (u.1 &&& 15) + 1 < 16 := by omega
    have heq : u.1 + 1 = 16 * (u.1 >>> 4) + ((u.1 &&& 15) + 1) := by omega
    rw [heq]
    obtain ⟨e1, e2⟩ := nibble_of_pair (a := u.1 >>> 4) hb15
    rw [e1, e2]
    omega

theorem polyDeg_shiftScalePoly_16 {deg : ℕ} (c : ℤ)
    {p : PolyAB} (hp : PolyDeg deg p) :
    PolyDeg (deg + 1) (shiftScalePoly 16 c p) := by
  unfold shiftScalePoly
  by_cases hc : (c == 0) = true
  · rw [if_pos hc]; exact polyDeg_nil (deg + 1)
  · rw [if_neg hc]
    refine ⟨List.Pairwise.map (fun kv : ℕ × ℤ => (kv.1 + 16, kv.2 * c))
      (fun _ _ h => Nat.add_lt_add_right h 16) hp.1, fun kv hkv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hkv
    have hub := hp.2 u hu
    obtain ⟨hdec, hlt16⟩ := nibble_decomp u.1
    have heq : u.1 + 16 = 16 * ((u.1 >>> 4) + 1) + (u.1 &&& 15) := by omega
    rw [heq]
    obtain ⟨e1, e2⟩ := nibble_of_pair (a := (u.1 >>> 4) + 1) hlt16
    rw [e1, e2]
    omega

theorem polyDeg_mulTri {deg : ℕ} (hd : deg + 1 ≤ 15) {p : PolyAB} (hp : PolyDeg deg p)
    (c10 c01 c00 : ℤ) :
    PolyDeg (deg + 1) (mulTri p c10 c01 c00) :=
  polyDeg_mergeAddPoly
    (polyDeg_mergeAddPoly
      (polyDeg_mono (Nat.le_succ deg) (polyDeg_scalePoly c00 hp))
      (polyDeg_shiftScalePoly_1 hd c01 hp))
    (polyDeg_shiftScalePoly_16 c10 hp)

theorem polyDeg_powTri :
    ∀ (n deg : ℕ) {p : PolyAB},
      deg + n ≤ 15 → PolyDeg deg p →
      ∀ c10 c01 c00, PolyDeg (deg + n) (powTri n c10 c01 c00 p)
  | 0, deg, _, _, hp, _, _, _ => by simpa [powTri] using hp
  | n + 1, deg, p, hd, hp, c10, c01, c00 => by
      unfold powTri
      have h1 := polyDeg_mulTri (by omega) hp c10 c01 c00
      have ih := polyDeg_powTri n (deg + 1) (by omega) h1 c10 c01 c00
      rwa [show deg + 1 + n = deg + (n + 1) by omega] at ih

theorem polyDeg_filterActiveAB {deg : ℕ} (km : ℕ) (sgn : ℤ)
    {p : PolyAB} (hp : PolyDeg deg p) :
    PolyDeg deg (filterActiveAB km sgn p) := by
  have haux : ∀ q : PolyAB, q.Pairwise (·.1 < ·.1) →
      (∀ kv ∈ q, (kv.1 >>> 4) + (kv.1 &&& 15) ≤ deg) →
      (filterActiveAB km sgn q).Pairwise (·.1 < ·.1) ∧
        (∀ kv ∈ filterActiveAB km sgn q,
          (∃ u ∈ q, u.1 = kv.1) ∧ (kv.1 >>> 4) + (kv.1 &&& 15) ≤ deg) := by
    intro q
    induction q with
    | nil =>
        intro _ _
        exact ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim⟩
    | cons kv qs ih =>
        intro hpw hdeg
        obtain ⟨hlt, hpw_qs⟩ := List.pairwise_cons.mp hpw
        obtain ⟨ih_pw, ih_mem⟩ := ih hpw_qs (fun u hu => hdeg u (List.mem_cons_of_mem _ hu))
        unfold filterActiveAB at ih_pw ih_mem ⊢
        simp only [List.foldr_cons]
        by_cases hc : (kv.1 >>> 4) + (kv.1 &&& 15) < km
        · rw [if_pos hc]
          refine ⟨List.pairwise_cons.mpr ⟨fun w hw => ?_, ih_pw⟩, fun w hw => ?_⟩
          · obtain ⟨⟨u, hu, heq⟩, _⟩ := ih_mem w hw
            rw [← heq]; exact hlt u hu
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact ⟨⟨kv, List.mem_cons_self .., rfl⟩, hdeg kv (List.mem_cons_self ..)⟩
            · obtain ⟨⟨u, hu, heq⟩, hd⟩ := ih_mem w hw'
              exact ⟨⟨u, List.mem_cons_of_mem _ hu, heq⟩, hd⟩
        · rw [if_neg hc]
          refine ⟨ih_pw, fun w hw => ?_⟩
          obtain ⟨⟨u, hu, heq⟩, hd⟩ := ih_mem w hw
          exact ⟨⟨u, List.mem_cons_of_mem _ hu, heq⟩, hd⟩
  obtain ⟨hpw', hmem'⟩ := haux p hp.1 hp.2
  exact ⟨hpw', fun kv hkv => (hmem' kv hkv).2⟩

theorem polyDeg_combineRolePoly {deg : ℕ} (rRaw : ℕ)
    {b0 b1 b2 b3 b4 : PolyAB}
    (h0 : PolyDeg deg b0) (h1 : PolyDeg deg b1) (h2 : PolyDeg deg b2)
    (h3 : PolyDeg deg b3) (h4 : PolyDeg deg b4) :
    PolyDeg deg (combineRolePoly rRaw b0 b1 b2 b3 b4) := by
  unfold combineRolePoly
  by_cases hr : (rRaw == 0) = true
  · rw [if_pos hr]; exact h0
  · rw [if_neg hr]
    exact polyDeg_mergeAddPoly
      (polyDeg_mergeAddPoly (polyDeg_scalePoly _ h1) (polyDeg_scalePoly _ h2))
      (polyDeg_mergeAddPoly (polyDeg_scalePoly _ h3) (polyDeg_scalePoly _ h4))

end Uniform2754.ChainDetailed.Product.RankCert
