import Uniform2754IncompleteMaskData
import Uniform2754IncompleteTopDigits
namespace Uniform2754.IncompleteTopEval

open Finset IncompleteCells IncompletePoly2 IncompleteWordEval IncompleteMaskEval IncompleteSolveCert
  IncompleteMaskData IncompleteSlotEval

/-! ### Constants -/

/-- Digit width of the rows packed in the older-name count. -/
@[irreducible] def WY : ℕ := 1280
/-- Fraction bits of the seed table, of the rounded word table and of the stored vector. -/
@[irreducible] def FV : ℕ := 200
@[irreducible] def FW : ℕ := 112
@[irreducible] def FT : ℕ := 128
/-- Digit bounds: rounded word numerators, packed return rows, seed entries, stored vector. -/
@[irreducible] def BW : ℕ := 118
@[irreducible] def BP : ℕ := 192
@[irreducible] def BV : ℕ := 192
@[irreducible] def BT : ℕ := 512

theorem WY_eq : WY = 1280 := by unfold WY; rfl
theorem FV_eq : FV = 200 := by unfold FV; rfl
theorem FW_eq : FW = 112 := by unfold FW; rfl
theorem FT_eq : FT = 128 := by unfold FT; rfl
theorem BW_eq : BW = 118 := by unfold BW; rfl
theorem BP_eq : BP = 192 := by unfold BP; rfl
theorem BV_eq : BV = 192 := by unfold BV; rfl
theorem BT_eq : BT = 512 := by unfold BT; rfl

/-- The common denominator of a stored digit against the exact sum. -/
def Cc : ℕ := Nat.factorial 29 * 2 ^ (FV + FW + D - FT)

/-- The weight of `y` older names kept: the scale of the mask tables and the ordering divisor. -/
def wt (y : ℕ) : ℕ := 2 ^ (11 * y) * (Nat.factorial 29 / Nat.factorial y)

/-! ### The functions the kernel evaluates -/

/-- `Σ_i w_i p_i` over two lists. -/
def dotL : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | n + 1, w :: ws, ps => w * ps.headD 0 + dotL n ws ps.tail

/-- `Σ_m (ws_m · pa) M_m`: the masks of one word size, each scaled by its packed row. -/
def sumM (pa : List ℕ) : ℕ → List P2 → List (List ℕ) → P2
  | 0, _, _ => []
  | n + 1, ms, ws =>
    addLL (scale2 (dotL 30 (ws.headD []) pa) (decT (ms.headD []))) (sumM pa n ms.tail ws.tail)

/-- `Σ_a` of the word sizes, each shifted by its `a - k` fresh names in both indices. -/
def sumA (k : ℕ) : ℕ → ℕ → List (List P2) → List (List (List ℕ)) → List (List ℕ) → P2
  | 0, _, _, _, _ => []
  | n + 1, a, mts, wss, pas =>
    addLL (shiftJ2 (a - k) (shiftE2 (a - k) (sumM (pas.headD []) 16 (mts.headD []) (wss.headD []))))
      (sumA k n (a + 1) mts.tail wss.tail pas.tail)

/-- `Σ_t digit_t(c) ws_t`. -/
def hadL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, c => c % 2 ^ W * w + hadL ws (c / 2 ^ W)

/-- Column sums: entry `A` is `Σ_j hadL (T j A) Y^j`. -/
def colS (ws : List ℕ) : ℕ → ℕ → P2 → List ℕ
  | 0, _, _ => []
  | n + 1, j, T => addL ((T.headD []).map fun c => hadL ws c * 2 ^ (WY * j)) (colS ws n (j + 1) T.tail)

/-- The digit masks of the rounding check and of the stored rows. -/
def HR : ℕ := hm WY (WY - 1) 31
def HT : ℕ := hm WY BT 30

/-- Row `A`: the stored row times `Cc` dominates the exact row digit by digit. -/
def rowChk (k : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | n + 1, A, es, ts =>
    (decide (es.headD 0 / 2 ^ (WY * A) % 2 ^ (WY * (30 - k - A)) ≤ ts.headD 0 * Cc)
      && (ts.headD 0 * Cc - es.headD 0 / 2 ^ (WY * A) % 2 ^ (WY * (30 - k - A))) &&& HR == 0
      && decide (ts.headD 0 < 2 ^ (WY * 30)) && ts.headD 0 &&& HT == 0)
    && rowChk k n (A + 1) es.tail ts.tail

/-- The exact rows of one group and one center count `k`. -/
def topRows (k : ℕ) (MTf MTt : List (List P2)) (Wf Wt : List (List (List ℕ))) (PA : List (List ℕ))
    (ws : List ℕ) : List ℕ :=
  colS ws 30 0 (addLL (sumA k 30 0 MTf (List.replicate k [] ++ Wf) PA)
    (sumA k 30 0 MTt (List.replicate k [] ++ Wt) PA))

def topChk (k : ℕ) (MTf MTt : List (List P2)) (Wf Wt : List (List (List ℕ))) (PA : List (List ℕ))
    (ws TP : List ℕ) : Bool :=
  rowChk k 30 0 (topRows k MTf MTt Wf Wt PA ws) TP

/-- The weights of the digits of a product: digit `t` holds `y = hi - t`. -/
def wsDef (hi : ℕ) : List ℕ := (List.range (hi + 1)).map fun t => wt (hi - t) * 2 ^ (WY * (hi - t))

/-- The seed entry `(i, h)` inside the group and the capacity. -/
def vsG (lo hi : ℕ) (Vs : List (List ℕ)) (i h : ℕ) : ℕ :=
  if lo ≤ h ∧ h ≤ hi ∧ i + h ≤ 29 then look Vs i h else 0

/-- The seed row `i` of a group, reversed: digit `u` holds `h = hi - u`. -/
def vrevL (lo hi : ℕ) (Vs : List (List ℕ)) (i : ℕ) : ℕ :=
  ((List.range (hi + 1)).map fun u => vsG lo hi Vs i (hi - u) * (2 ^ W) ^ u).sum

/-- The packed return rows: entry `(a, i)` is the seed row `i` times `(1 + rho X)^(a - i)`, where
the return fee of the block is `rho / 2^11` (`rho = 8` from cut 32, `rho = 4` from cut 28). -/
def pnaDef (rho lo hi : ℕ) (Vs : List (List ℕ)) : List (List ℕ) :=
  (List.range 30).map fun a => (List.range (a + 1)).map fun i =>
    vrevL lo hi Vs i * (1 + rho * 2 ^ W) ^ (a - i) % (2 ^ W) ^ (hi + 1)

/-! ### Generators (used only through `eval%`) -/

/-- The stored rows from the exact rows: every digit divided by `Cc`, rounded up. -/
def topGenRow (k : ℕ) (E : List ℕ) : List ℕ :=
  (List.range (30 - k)).map fun A =>
    ((List.range (30 - k - A)).map fun U =>
      cdiv (E.getD A 0 / 2 ^ (WY * A) / 2 ^ (WY * U) % 2 ^ WY) Cc * 2 ^ (WY * U)).sum

/-! ### What the functions compute -/

theorem dotL_eq : ∀ n ws ps, dotL n ws ps = ∑ i ∈ range n, ws.getD i 0 * ps.getD i 0 := by
  intro n
  induction n with
  | zero => intro ws ps; simp [dotL]
  | succ n ih =>
    intro ws ps
    cases ws with
    | nil => simp [dotL]
    | cons w ws =>
      rw [dotL, ih, sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [getD_zero_headD]
      congr 1
      exact sum_congr rfl fun i _ => by rw [getD_tail]

theorem look_sumM (pa : List ℕ) : ∀ n ms ws j e, look (sumM pa n ms ws) j e
    = ∑ m ∈ range n, dotL 30 (ws.getD m []) pa * look (decT (ms.getD m [])) j e := by
  intro n
  induction n with
  | zero => intro ms ws j e; simp [sumM, look_nil]
  | succ n ih =>
    intro ms ws j e
    rw [sumM, look_addLL, look_scale2, ih, sum_range_succ', add_comm, getD_zero_headD, getD_zero_headD]
    congr 1
    exact sum_congr rfl fun i _ => by rw [getD_tail, getD_tail]

theorem look_sumA (k : ℕ) : ∀ n a mts wss pas j e, look (sumA k n a mts wss pas) j e
    = ∑ i ∈ range n, if a + i - k ≤ j then (if a + i - k ≤ e then
        look (sumM (pas.getD i []) 16 (mts.getD i []) (wss.getD i [])) (j - (a + i - k)) (e - (a + i - k))
        else 0) else 0 := by
  intro n
  induction n with
  | zero => intro a mts wss pas j e; simp [sumA, look_nil]
  | succ n ih =>
    intro a mts wss pas j e
    rw [sumA, look_addLL, look_shiftJ2, ih, sum_range_succ', add_comm]
    simp only [look_shiftE2, add_zero, getD_zero_headD]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [getD_tail, getD_tail, getD_tail, show a + 1 + i = a + (i + 1) by omega]

theorem hadL_eq : ∀ ws c, hadL ws c = ∑ t ∈ range ws.length, dg W c t * ws.getD t 0 := by
  intro ws
  induction ws with
  | nil => intro c; simp [hadL]
  | cons w ws ih =>
    intro c
    rw [hadL, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, dg_succ]
    congr 1
    unfold dg
    rw [pow_zero, Nat.div_one]

theorem hadL_zero (ws : List ℕ) : hadL ws 0 = 0 := by
  rw [hadL_eq]
  exact sum_eq_zero fun t _ => by rw [dg_zero, zero_mul]

theorem getD_colS (ws : List ℕ) : ∀ n j0 T A, (colS ws n j0 T).getD A 0
    = ∑ j ∈ range n, hadL ws (look T j A) * 2 ^ (WY * (j0 + j)) := by
  intro n
  induction n with
  | zero => intro j0 T A; simp [colS]
  | succ n ih =>
    intro j0 T A
    rw [colS, getD_addL, ih, getD_map0 (fun c => hadL ws c * 2 ^ (WY * j0)) _ A 0 0 (by rw [hadL_zero, zero_mul]),
      sum_range_succ', add_comm]
    have e0 : look T 0 A = (T.headD []).getD A 0 := by unfold look; rw [getD_zero_headD]
    rw [e0, add_zero]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have e1 : look T.tail j A = look T (j + 1) A := by unfold look; rw [getD_tail]
    rw [e1, show j0 + 1 + j = j0 + (j + 1) by omega]

theorem rowChk_spec (k : ℕ) : ∀ n A0 es ts, rowChk k n A0 es ts = true → ∀ A < n,
    es.getD A 0 / 2 ^ (WY * (A0 + A)) % 2 ^ (WY * (30 - k - (A0 + A))) ≤ ts.getD A 0 * Cc
      ∧ (ts.getD A 0 * Cc - es.getD A 0 / 2 ^ (WY * (A0 + A)) % 2 ^ (WY * (30 - k - (A0 + A)))) &&& HR = 0
      ∧ ts.getD A 0 < 2 ^ (WY * 30) ∧ ts.getD A 0 &&& HT = 0 := by
  intro n
  induction n with
  | zero => intro A0 es ts _ A hA; omega
  | succ n ih =>
    intro A0 es ts h A hA
    unfold rowChk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases A with
    | zero =>
      rw [getD_zero_headD, getD_zero_headD, add_zero]
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    | succ A =>
      have := ih (A0 + 1) es.tail ts.tail h.2 A (by omega)
      rwa [getD_tail, getD_tail, show A0 + 1 + A = A0 + (A + 1) by omega] at this

/-! ### The table of one group and one center count -/

section Top

variable (k : ℕ) (MT : Bool → List (List P2)) (Wk : Bool → List (List (List ℕ))) (PA : List (List ℕ))

/-- The rounded word numerator at `a` names in the word (`a - k` fresh), mask `m`, `i` survivors. -/
def wq (good : Bool) (a m i : ℕ) : ℕ :=
  (((List.replicate k [] ++ Wk good).getD a []).getD m []).getD i 0

/-- The packed return row of `i` survivors among `a` names. -/
def pq (a i : ℕ) : ℕ := (PA.getD a []).getD i 0

/-- The packed row of one word size and mask: the survivors summed out. -/
def Qn (good : Bool) (a m : ℕ) : ℕ :=
  dotL 30 (((List.replicate k [] ++ Wk good).getD a []).getD m []) (PA.getD a [])

theorem Qn_eq (good : Bool) (a m : ℕ) :
    Qn k Wk PA good a m = ∑ i ∈ range 30, wq k Wk good a m i * pq PA a i := dotL_eq _ _ _

/-- The table of one group and `k`: cell `(j, e)` collects every word size and mask. -/
def Tk : P2 :=
  addLL (sumA k 30 0 (MT false) (List.replicate k [] ++ Wk false) PA)
    (sumA k 30 0 (MT true) (List.replicate k [] ++ Wk true) PA)

/-- Good flag, word size, mask. -/
def idx : Finset (Bool × ℕ × ℕ) := univ ×ˢ range 30 ×ˢ range 16

def Af (j e : ℕ) (κ : Bool × ℕ × ℕ) : ℕ :=
  if κ.2.1 - k ≤ j ∧ κ.2.1 - k ≤ e then Qn k Wk PA κ.1 κ.2.1 κ.2.2 else 0

def Bf (j e : ℕ) (κ : Bool × ℕ × ℕ) : ℕ :=
  look (tabAt (MT κ.1) κ.2.1 κ.2.2) (j - (κ.2.1 - k)) (e - (κ.2.1 - k))

theorem look_sumA_good (good : Bool) (j e : ℕ) :
    look (sumA k 30 0 (MT good) (List.replicate k [] ++ Wk good) PA) j e
      = ∑ a ∈ range 30, ∑ m ∈ range 16, Af k Wk PA j e (good, a, m) * Bf k MT j e (good, a, m) := by
  rw [look_sumA]
  refine sum_congr rfl fun a _ => ?_
  rw [zero_add, look_sumM]
  by_cases h : a - k ≤ j ∧ a - k ≤ e
  · rw [if_pos h.1, if_pos h.2]
    refine sum_congr rfl fun m _ => ?_
    unfold Af Bf Qn tabAt
    rw [if_pos h]
  · have e0 : ∀ x : ℕ, (if a - k ≤ j then (if a - k ≤ e then x else 0) else 0) = 0 := by
      intro x
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ h
      · rfl
      · rfl
    rw [e0]
    refine (sum_eq_zero fun m _ => ?_).symm
    unfold Af
    rw [if_neg h, zero_mul]

theorem look_Tk (j e : ℕ) :
    look (Tk k MT Wk PA) j e = ∑ κ ∈ idx, Af k Wk PA j e κ * Bf k MT j e κ := by
  unfold Tk idx
  rw [look_addLL, look_sumA_good, look_sumA_good, sum_product, Fintype.sum_bool, add_comm, sum_product,
    sum_product]

variable (hW : ∀ good a m i, a < 30 → m < 16 → i ≤ a → wq k Wk good a m i < 2 ^ BW)
  (hP : ∀ a i, pq PA a i < (2 ^ W) ^ 30 ∧ ∀ l, dg W (pq PA a i) l < 2 ^ BP)
  (hP0 : ∀ a i, a < i → pq PA a i = 0)

include hW hP hP0 in
theorem Qn_term (good : Bool) (a m i l : ℕ) (ha : a < 30) (hm : m < 16) :
    wq k Wk good a m i * dg W (pq PA a i) l ≤ 2 ^ BW * 2 ^ BP := by
  by_cases h : i ≤ a
  · exact Nat.mul_le_mul (le_of_lt (hW good a m i ha hm h)) (le_of_lt ((hP a i).2 l))
  · rw [hP0 a i (by omega), dg_zero, mul_zero]; positivity

include hW hP hP0 in
theorem Qn_sum (good : Bool) (a m l : ℕ) (ha : a < 30) (hm : m < 16) :
    ∑ i ∈ range 30, wq k Wk good a m i * dg W (pq PA a i) l < 2 ^ (BW + BP + 5) := by
  calc ∑ i ∈ range 30, wq k Wk good a m i * dg W (pq PA a i) l
      ≤ ∑ _i ∈ range 30, 2 ^ BW * 2 ^ BP := sum_le_sum fun i _ => Qn_term k Wk PA hW hP hP0 good a m i l ha hm
    _ = 30 * 2 ^ (BW + BP) := by rw [sum_const, card_range, smul_eq_mul, pow_add]
    _ < 2 ^ 5 * 2 ^ (BW + BP) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (BW + BP + 5) := by rw [← pow_add, add_comm]

theorem BQ_le : BW + BP + 5 ≤ W := by rw [BW_eq, BP_eq, W_eq]; norm_num

include hW hP hP0 in
theorem Qn_dg (good : Bool) (a m l : ℕ) (ha : a < 30) (hm : m < 16) :
    dg W (Qn k Wk PA good a m) l = ∑ i ∈ range 30, wq k Wk good a m i * dg W (pq PA a i) l := by
  rw [Qn_eq]
  exact dg_sum_scalar W 30 (range 30) _ _ (fun i _ => (hP a i).1)
    (fun l => lt_of_lt_of_le (Qn_sum k Wk PA hW hP hP0 good a m l ha hm) (Nat.pow_le_pow_right (by norm_num) BQ_le)) l

include hW hP hP0 in
theorem Qn_lt (good : Bool) (a m : ℕ) (ha : a < 30) (hm : m < 16) : Qn k Wk PA good a m < (2 ^ W) ^ 30 := by
  rw [Qn_eq, sum_scalar_val W 30 (range 30) _ _ (fun i _ => (hP a i).1)]
  exact val_lt W _ 30 fun l =>
    lt_of_lt_of_le (Qn_sum k Wk PA hW hP hP0 good a m l ha hm) (Nat.pow_le_pow_right (by norm_num) BQ_le)

theorem idx_mem (κ : Bool × ℕ × ℕ) (h : κ ∈ idx) : κ.2.1 ≤ 29 ∧ κ.2.2 < 16 := by
  unfold idx at h
  simp only [mem_product, mem_univ, mem_range, true_and] at h
  omega

include hW hP hP0 in
theorem Af_lt (j e : ℕ) (κ : Bool × ℕ × ℕ) (hκ : κ ∈ idx) : Af k Wk PA j e κ < (2 ^ W) ^ 30 := by
  obtain ⟨h1, h2⟩ := idx_mem κ hκ
  unfold Af
  split_ifs
  · exact Qn_lt k Wk PA hW hP hP0 _ _ _ (by omega) h2
  · positivity

include hW hP hP0 in
theorem Af_dg_le (j e : ℕ) (κ : Bool × ℕ × ℕ) (hκ : κ ∈ idx) (l : ℕ) :
    dg W (Af k Wk PA j e κ) l ≤ 2 ^ (BW + BP + 5) := by
  obtain ⟨h1, h2⟩ := idx_mem κ hκ
  unfold Af
  split_ifs
  · rw [Qn_dg k Wk PA hW hP hP0 _ _ _ _ (by omega) h2]
    exact le_of_lt (Qn_sum k Wk PA hW hP hP0 _ _ _ l (by omega) h2)
  · rw [dg_zero]; positivity

variable (hM : ∀ good, ∀ a ≤ 29, ∀ m < 16, cellsOk (hm W Bb 30) (tabAt (MT good) a m) = true)

theorem idx_card : idx.card = 960 := by
  unfold idx
  rw [card_product, card_product, card_univ, Fintype.card_bool, card_range, card_range]

include hW hP hP0 hM in
theorem Tk_sum (j e l : ℕ) :
    ∑ κ ∈ idx, conv (dg W (Af k Wk PA j e κ)) (dg W (Bf k MT j e κ)) l < 2 ^ (W - 1) := by
  have hc : ∀ κ ∈ idx, conv (dg W (Af k Wk PA j e κ)) (dg W (Bf k MT j e κ)) l
      ≤ 30 * (2 ^ (BW + BP + 5) * 2 ^ Bb) := by
    intro κ hκ
    obtain ⟨h1, h2⟩ := idx_mem κ hκ
    exact conv_le _ _ 29 _ _ (fun i hi => dg_zero_of_lt W _ 30 i (Af_lt k Wk PA hW hP hP0 j e κ hκ) hi)
      (fun i => Af_dg_le k Wk PA hW hP hP0 j e κ hκ i)
      (fun i => le_of_lt ((cellsOk_spec _ (hM κ.1 κ.2.1 h1 κ.2.2 h2) _ _).2 i)) l
  calc ∑ κ ∈ idx, conv (dg W (Af k Wk PA j e κ)) (dg W (Bf k MT j e κ)) l
      ≤ ∑ _κ ∈ idx, 30 * (2 ^ (BW + BP + 5) * 2 ^ Bb) := sum_le_sum hc
    _ = 28800 * 2 ^ 619 := by
        rw [sum_const, idx_card, smul_eq_mul, ← pow_add, BW_eq, BP_eq, Bb_eq]; ring
    _ < 2 ^ 15 * 2 ^ 619 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ 634 := by rw [← pow_add]
    _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by rw [W_eq]; norm_num)

include hW hP hP0 hM in
/-- **Digits of a cell**: the correlations of the packed rows with the mask cells, summed. -/
theorem Tk_dg (j e l : ℕ) : dg W (look (Tk k MT Wk PA) j e) l
    = ∑ κ ∈ idx, conv (dg W (Af k Wk PA j e κ)) (dg W (Bf k MT j e κ)) l := by
  rw [look_Tk]
  refine dg_sum_mul W 29 idx _ _ (fun κ hκ => Af_lt k Wk PA hW hP hP0 j e κ hκ) (fun κ hκ => ?_) (fun l' => ?_) l
  · obtain ⟨h1, h2⟩ := idx_mem κ hκ
    exact (cellsOk_spec _ (hM κ.1 κ.2.1 h1 κ.2.2 h2) _ _).1
  · exact lt_of_lt_of_le (Tk_sum k MT Wk PA hW hP hP0 hM j e l')
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

end Top

/-! ### Rows packed in the older-name count -/

/-- Digit `y` of a column entry: the digit of `c` that holds `y` kept names, weighted. -/
def hf (hi c y : ℕ) : ℕ := if y ≤ hi then dg W c (hi - y) * wt y else 0

theorem wsDef_getD (hi t : ℕ) (ht : t ≤ hi) : (wsDef hi).getD t 0 = wt (hi - t) * 2 ^ (WY * (hi - t)) := by
  unfold wsDef
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl

theorem wsDef_length (hi : ℕ) : (wsDef hi).length = hi + 1 := by simp [wsDef]

theorem hadL_val (hi c : ℕ) (h : hi ≤ 29) : hadL (wsDef hi) c = val WY (hf hi c) 30 := by
  rw [hadL_eq, wsDef_length, ← sum_range_reflect]
  unfold IncompleteCells.val
  rw [← sum_subset (range_subset_range.mpr (show hi + 1 ≤ 30 by omega))]
  · refine sum_congr rfl fun y hy => ?_
    rw [mem_range] at hy
    have e : hi + 1 - 1 - y = hi - y := by omega
    rw [e, wsDef_getD hi _ (by omega), show hi - (hi - y) = y by omega]
    unfold hf
    rw [if_pos (by omega), ← pow_mul, mul_assoc]
  · intro y _ hy
    rw [mem_range] at hy
    unfold hf
    rw [if_neg (by omega), zero_mul]

theorem fact29_lt : Nat.factorial 29 < 2 ^ 103 := by decide +kernel

theorem wt_lt (y : ℕ) (hy : y ≤ 29) : wt y < 2 ^ 422 := by
  unfold wt
  calc 2 ^ (11 * y) * (Nat.factorial 29 / Nat.factorial y)
      ≤ 2 ^ 319 * Nat.factorial 29 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.div_le_self _ _)
    _ < 2 ^ 319 * 2 ^ 103 := Nat.mul_lt_mul_of_pos_left fact29_lt (by positivity)
    _ = 2 ^ 422 := by rw [← pow_add]

theorem hf_lt (hi c y : ℕ) (h : hi ≤ 29) : hf hi c y < 2 ^ (W + 422) := by
  unfold hf
  split_ifs with hy
  · rw [pow_add]
    exact Nat.mul_lt_mul'' (dg_lt W c _) (wt_lt y (by omega))
  · positivity

theorem conv_pow (f : ℕ → ℕ) (j u : ℕ) :
    conv f (fun i => if i = j then 1 else 0) u = if j ≤ u then f (u - j) else 0 := by
  unfold conv
  dsimp only
  split_ifs with h
  · rw [sum_eq_single (u - j)]
    · rw [if_pos (by omega), mul_one]
    · intro b hb hne
      rw [mem_range] at hb
      rw [if_neg (by omega), mul_zero]
    · intro hn
      exact absurd (mem_range.mpr (by omega)) hn
  · refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [if_neg (by omega), mul_zero]

theorem WY_pos : 0 < WY := by rw [WY_eq]; norm_num

theorem hf_sum (hi : ℕ) (h : hi ≤ 29) (T : P2) (A u : ℕ) :
    ∑ j ∈ range 30, (if j ≤ u then hf hi (look T j A) (u - j) else 0) < 2 ^ (WY - 1) := by
  calc ∑ j ∈ range 30, (if j ≤ u then hf hi (look T j A) (u - j) else 0)
      ≤ ∑ _j ∈ range 30, 2 ^ (W + 422) := sum_le_sum fun j _ => by
        split_ifs
        · exact le_of_lt (hf_lt hi _ _ h)
        · positivity
    _ = 30 * 2 ^ (W + 422) := by rw [sum_const, card_range, smul_eq_mul]
    _ < 2 ^ 5 * 2 ^ (W + 422) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (5 + (W + 422)) := by rw [← pow_add]
    _ ≤ 2 ^ (WY - 1) := Nat.pow_le_pow_right (by norm_num) (by rw [W_eq, WY_eq]; norm_num)

/-- **Digits of a column entry**: digit `u` collects the cells `j ≤ u` at `y = u - j` kept names. -/
theorem colS_dg (hi : ℕ) (h : hi ≤ 29) (T : P2) (A u : ℕ) :
    dg WY ((colS (wsDef hi) 30 0 T).getD A 0) u
      = ∑ j ∈ range 30, if j ≤ u then hf hi (look T j A) (u - j) else 0 := by
  have hW1 : (2 : ℕ) ^ (W + 422) ≤ 2 ^ WY := Nat.pow_le_pow_right (by norm_num) (by rw [W_eq, WY_eq]; norm_num)
  have hlt : ∀ c y, hf hi c y < 2 ^ WY := fun c y => lt_of_lt_of_le (hf_lt hi c y h) hW1
  have hz : ∀ c y, 30 ≤ y → hf hi c y = 0 := fun c y hy => by unfold hf; rw [if_neg (by omega)]
  have hdA : ∀ c i, dg WY (hadL (wsDef hi) c) i = hf hi c i := fun c i => by
    rw [hadL_val hi c h]; exact dg_val WY _ 30 (hlt c) (hz c) i
  have e : (colS (wsDef hi) 30 0 T).getD A 0
      = ∑ j ∈ range 30, hadL (wsDef hi) (look T j A) * (2 ^ WY) ^ j := by
    rw [getD_colS]
    exact sum_congr rfl fun j _ => by rw [zero_add, pow_mul]
  rw [e, dg_sum_mul WY 29 (range 30) _ _ (fun j _ => by rw [hadL_val hi _ h]; exact val_lt WY _ 30 (hlt _))
    (fun j hj => by
      rw [mem_range] at hj
      exact Nat.pow_lt_pow_right (Nat.one_lt_two_pow (by have := WY_pos; omega)) hj)]
  · refine sum_congr rfl fun j _ => ?_
    rw [← conv_pow]
    exact conv_congr _ _ _ _ u (fun i _ => hdA _ i) (fun i _ => dg_pow_self WY WY_pos j i)
  · intro l
    have := hf_sum hi h T A l
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
    refine sum_congr rfl fun j _ => ?_
    rw [← conv_pow]
    exact conv_congr _ _ _ _ l (fun i _ => hdA _ i) (fun i _ => dg_pow_self WY WY_pos j i)

theorem Cc_lt : Cc < 2 ^ 351 := by
  unfold Cc
  rw [FV_eq, FW_eq, D_eq, FT_eq]
  calc Nat.factorial 29 * 2 ^ (200 + 112 + 64 - 128) < 2 ^ 103 * 2 ^ (200 + 112 + 64 - 128) :=
        Nat.mul_lt_mul_of_pos_right fact29_lt (by positivity)
    _ = 2 ^ 351 := by rw [← pow_add]

/-- **The stored rows dominate the exact rows.**  For a checked row `A` and `U` older names within
the capacity, the stored digit times `Cc` is at least the exact digit. -/
theorem rows_spec (k hi : ℕ) (h : hi ≤ 29) (T : P2) (TP : List ℕ)
    (hc : rowChk k 30 0 (colS (wsDef hi) 30 0 T) TP = true) (A U : ℕ) (hAU : k + A + U ≤ 29) :
    ∑ j ∈ range 30, (if j ≤ U + A then hf hi (look T j A) (U + A - j) else 0)
      ≤ dg WY (TP.getD A 0) U * Cc := by
  obtain ⟨hle, hland, hT30, hTl⟩ := rowChk_spec k 30 0 _ TP hc A (by omega)
  rw [zero_add, pow_mul, pow_mul] at hle hland
  rw [pow_mul] at hT30
  set E := (colS (wsDef hi) 30 0 T).getD A 0 with hE
  set R := E / (2 ^ WY) ^ A % (2 ^ WY) ^ (30 - k - A) with hR
  set Tn := TP.getD A 0 with hTn
  have hX1 : (1 : ℕ) < 2 ^ WY := Nat.one_lt_two_pow (by have := WY_pos; omega)
  have hRlt : R < (2 ^ WY) ^ (30 - k - A) := Nat.mod_lt _ (by positivity)
  have hR31 : R < (2 ^ WY) ^ 31 := lt_of_lt_of_le hRlt (Nat.pow_le_pow_right (by positivity) (by omega))
  have hT31 : Tn < (2 ^ WY) ^ 31 := lt_of_lt_of_le hT30 (Nat.pow_le_pow_right (by positivity) (by norm_num))
  have hCX : Cc < 2 ^ WY := lt_of_lt_of_le Cc_lt (Nat.pow_le_pow_right (by norm_num) (by rw [WY_eq]; norm_num))
  have hTc : Tn * Cc < (2 ^ WY) ^ 31 := by
    calc Tn * Cc < (2 ^ WY) ^ 30 * 2 ^ WY := Nat.mul_lt_mul'' hT30 hCX
      _ = (2 ^ WY) ^ 31 := by rw [← pow_succ]
  have hdR : ∀ l, dg WY R l = if l < 30 - k - A then dg WY E (l + A) else 0 := by
    intro l
    split_ifs with hl
    · rw [hR, dg_mod_pow WY _ _ l hl, dg_div_pow]
    · exact dg_zero_of_lt WY R _ l hRlt (by omega)
  have hdE : ∀ l, dg WY R l < 2 ^ (WY - 1) := by
    intro l
    rw [hdR]
    split_ifs
    · rw [hE, colS_dg hi h]; exact hf_sum hi h T A _
    · positivity
  have hdT : ∀ l, dg WY Tn l * Cc < 2 ^ WY := by
    intro l
    have := dg_lt_of_land WY BT (by rw [BT_eq, WY_eq]; norm_num) Tn 30 hT30 hTl l
    calc dg WY Tn l * Cc < 2 ^ BT * 2 ^ 351 := Nat.mul_lt_mul'' this Cc_lt
      _ = 2 ^ (BT + 351) := by rw [← pow_add]
      _ ≤ 2 ^ WY := Nat.pow_le_pow_right (by norm_num) (by rw [BT_eq, WY_eq]; norm_num)
  have key := dg_le_of_round WY 31 WY_pos R Tn Cc hR31 hTc hdE hT31 hdT hle hland U
  rw [hdR, if_pos (by omega), hE, colS_dg hi h] at key
  exact key

#print axioms Tk_dg
#print axioms rows_spec

/-! ### The packed return rows -/

/-- The digit mask of a packed return row. -/
def HP : ℕ := hm W BP 30

/-- Every packed return row has at most 30 digits, each below `2^BP`. -/
def paOk (PA : List (List ℕ)) : Bool :=
  PA.all fun row => row.all fun x => decide (x < 2 ^ (W * 30)) && x &&& HP == 0

theorem paOk_spec (PA : List (List ℕ)) (h : paOk PA = true) (a i : ℕ) :
    pq PA a i < (2 ^ W) ^ 30 ∧ ∀ l, dg W (pq PA a i) l < 2 ^ BP := by
  unfold paOk at h
  rw [List.all_eq_true] at h
  unfold pq
  have z : (0 : ℕ) < (2 ^ W) ^ 30 ∧ ∀ l, dg W 0 l < 2 ^ BP := ⟨by positivity, fun l => by rw [dg_zero]; positivity⟩
  by_cases ha : a < PA.length
  · have hr := h (PA.getD a []) (by rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha)
    rw [List.all_eq_true] at hr
    by_cases hi : i < (PA.getD a []).length
    · have hx := hr ((PA.getD a []).getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
      have h1 : (PA.getD a []).getD i 0 < (2 ^ W) ^ 30 := by rw [← pow_mul]; exact hx.1
      exact ⟨h1, dg_lt_of_land W BP (by rw [W_eq, BP_eq]; norm_num) _ 30 h1 hx.2⟩
    · rw [getD_ge _ i 0 (by omega)]; exact z
  · rw [getD_ge PA a [] (by omega)]; exact z

theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem getD_map_range {α : Type} (n : ℕ) (f : ℕ → α) (d : α) (a : ℕ) :
    ((List.range n).map f).getD a d = if a < n then f a else d := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
  · rw [getD_ge _ a d (by simpa using h)]

/-- A product of two numbers of at most `n + 1` digits, when no digit carries. -/
theorem dg_mul (w n A B : ℕ) (hA : A < (2 ^ w) ^ (n + 1)) (hB : B < (2 ^ w) ^ (n + 1))
    (hX : ∀ l, conv (dg w A) (dg w B) l < 2 ^ w) (l : ℕ) :
    dg w (A * B) l = conv (dg w A) (dg w B) l := by
  have := dg_sum_mul w n (range 1) (fun _ => A) (fun _ => B) (fun _ _ => hA) (fun _ _ => hB)
    (fun l => by simpa using hX l) l
  simpa using this

section Pna

variable (rho : ℕ) (hrho : rho ≤ 8) (lo hi : ℕ) (Vs : List (List ℕ)) (hhi : hi ≤ 29)
  (hV : ∀ i h, look Vs i h < 2 ^ BV)

/-- The reversed seed row, as a digit sequence. -/
def vrevF (i u : ℕ) : ℕ := if u ≤ hi then vsG lo hi Vs i (hi - u) else 0

/-- The digits of the power that holds the returns. -/
def binF (n r : ℕ) : ℕ := n.choose r * rho ^ r

include hV in
theorem vsG_lt (i h : ℕ) : vsG lo hi Vs i h < 2 ^ BV := by
  unfold vsG
  split_ifs
  · exact hV i h
  · positivity

theorem vrevL_val (i : ℕ) : vrevL lo hi Vs i = val W (vrevF lo hi Vs i) (hi + 1) := by
  unfold vrevL IncompleteCells.val
  rw [sum_map_range]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  unfold vrevF
  rw [if_pos (by omega)]

include hV in
theorem vrevF_lt (i u : ℕ) : vrevF lo hi Vs i u < 2 ^ BV := by
  unfold vrevF
  split_ifs
  · exact vsG_lt lo hi Vs hV i _
  · positivity

theorem BV_lt_W : BV < W := by rw [BV_eq, W_eq]; norm_num

include hV in
theorem vrevL_dg (i u : ℕ) : dg W (vrevL lo hi Vs i) u = vrevF lo hi Vs i u := by
  rw [vrevL_val]
  exact dg_val W _ (hi + 1)
    (fun l => lt_trans (vrevF_lt lo hi Vs hV i l) (Nat.pow_lt_pow_right (by norm_num) BV_lt_W))
    (fun l hl => by unfold vrevF; rw [if_neg (by omega)]) u

include hhi hV in
theorem vrevL_lt (i : ℕ) : vrevL lo hi Vs i < (2 ^ W) ^ 30 := by
  rw [vrevL_val]
  exact lt_of_lt_of_le (val_lt W _ (hi + 1)
    (fun l => lt_trans (vrevF_lt lo hi Vs hV i l) (Nat.pow_lt_pow_right (by norm_num) BV_lt_W)))
    (Nat.pow_le_pow_right (by positivity) (by omega))

include hrho in
theorem nine_lt (n : ℕ) (hn : n ≤ 29) : (rho + 1) ^ n < 2 ^ 92 :=
  calc (rho + 1) ^ n ≤ 9 ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ 9 ^ 29 := Nat.pow_le_pow_right (by norm_num) hn
    _ < 2 ^ 92 := by norm_num

include hrho in
theorem binF_dg (n r : ℕ) (hn : n ≤ 29) : dg W ((1 + rho * 2 ^ W) ^ n) r = binF rho n r :=
  dg_binom W rho n r
    (lt_trans (nine_lt rho hrho n hn) (Nat.pow_lt_pow_right (by norm_num) (by rw [W_eq]; norm_num)))

include hrho in
theorem binF_lt (n r : ℕ) (hn : n ≤ 29) : binF rho n r < 2 ^ 92 :=
  lt_of_le_of_lt (choose_mul_le rho n r) (nine_lt rho hrho n hn)

include hrho in
theorem bin_lt (n : ℕ) (hn : n ≤ 29) : (1 + rho * 2 ^ W) ^ n < (2 ^ W) ^ 30 := by
  have h1 : 1 + rho * 2 ^ W < 2 ^ 4 * 2 ^ W := by
    have : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have h8 : rho * 2 ^ W ≤ 8 * 2 ^ W := Nat.mul_le_mul_right _ hrho
    omega
  calc (1 + rho * 2 ^ W) ^ n ≤ (1 + rho * 2 ^ W) ^ 29 := Nat.pow_le_pow_right (by positivity) hn
    _ < (2 ^ 4 * 2 ^ W) ^ 29 := Nat.pow_lt_pow_left h1 (by norm_num)
    _ = 2 ^ (4 * 29 + W * 29) := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ (W * 30) := Nat.pow_le_pow_right (by norm_num) (by rw [W_eq]; norm_num)
    _ = (2 ^ W) ^ 30 := by rw [pow_mul]

include hrho hhi hV in
theorem pna_conv_lt (i n : ℕ) (hn : n ≤ 29) (l : ℕ) :
    conv (dg W (vrevL lo hi Vs i)) (dg W ((1 + rho * 2 ^ W) ^ n)) l < 2 ^ W := by
  have := conv_le (dg W (vrevL lo hi Vs i)) (dg W ((1 + rho * 2 ^ W) ^ n)) 29 (2 ^ BV) (2 ^ 92)
    (fun j hj => dg_zero_of_lt W _ 30 j (vrevL_lt lo hi Vs hhi hV i) hj)
    (fun j => by rw [vrevL_dg lo hi Vs hV]; exact le_of_lt (vrevF_lt lo hi Vs hV i j))
    (fun j => by rw [binF_dg rho hrho n j hn]; exact le_of_lt (binF_lt rho hrho n j hn)) l
  calc conv (dg W (vrevL lo hi Vs i)) (dg W ((1 + rho * 2 ^ W) ^ n)) l ≤ (29 + 1) * (2 ^ BV * 2 ^ 92) := this
    _ < 2 ^ 5 * (2 ^ BV * 2 ^ 92) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (5 + (BV + 92)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by rw [BV_eq, W_eq]; norm_num)

theorem pq_pna (a i : ℕ) : pq (pnaDef rho lo hi Vs) a i
    = if a < 30 ∧ i ≤ a then vrevL lo hi Vs i * (1 + rho * 2 ^ W) ^ (a - i) % (2 ^ W) ^ (hi + 1) else 0 := by
  unfold pq pnaDef
  rw [getD_map_range]
  by_cases ha : a < 30
  · rw [if_pos ha, getD_map_range]
    by_cases hi' : i ≤ a
    · rw [if_pos (by omega), if_pos ⟨ha, hi'⟩]
    · rw [if_neg (by omega), if_neg (fun h => hi' h.2)]
  · rw [if_neg ha, if_neg (fun h => ha h.1)]; rfl

theorem pq_pna_zero (a i : ℕ) (h : a < i) : pq (pnaDef rho lo hi Vs) a i = 0 := by
  rw [pq_pna, if_neg (by omega)]

include hrho hhi hV in
/-- **Digits of a packed return row**: at the digit of `s` names, the seed row contracted against
the return counts. -/
theorem pq_pna_dg (a i s : ℕ) (ha : a < 30) (hi' : i ≤ a) (hs : s ≤ hi) :
    dg W (pq (pnaDef rho lo hi Vs) a i) (hi - s)
      = ∑ r ∈ range (hi - s + 1), vsG lo hi Vs i (s + r) * binF rho (a - i) r := by
  rw [pq_pna, if_pos ⟨ha, hi'⟩, dg_mod_pow W _ _ _ (by omega),
    dg_mul W 29 _ _ (vrevL_lt lo hi Vs hhi hV i) (bin_lt rho hrho (a - i) (by omega))
      (pna_conv_lt rho hrho lo hi Vs hhi hV i (a - i) (by omega)),
    ← conv_reflect (vsG lo hi Vs i) (binF rho (a - i)) hi s hs]
  refine conv_congr _ _ _ _ _ (fun u hu => ?_) (fun u _ => binF_dg rho hrho (a - i) u (by omega))
  rw [vrevL_dg lo hi Vs hV]
  unfold vrevF
  rw [if_pos (by omega)]

end Pna

#print axioms paOk_spec
#print axioms pq_pna_dg

/-! ### The seed table -/

/-- Every entry of the seed table is below `2^BV`. -/
def vsOk (Vs : List (List ℕ)) : Bool := Vs.all fun row => row.all fun x => decide (x < 2 ^ BV)

theorem vsOk_spec (Vs : List (List ℕ)) (h : vsOk Vs = true) (i j : ℕ) : look Vs i j < 2 ^ BV := by
  unfold vsOk at h
  rw [List.all_eq_true] at h
  unfold look
  by_cases hi : i < Vs.length
  · have hr := h (Vs.getD i []) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    rw [List.all_eq_true] at hr
    by_cases hj : j < (Vs.getD i []).length
    · have hx := hr ((Vs.getD i []).getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      simpa using hx
    · rw [getD_ge _ j 0 (by omega)]; positivity
  · rw [getD_ge Vs i [] (by omega)]; simp

/-! ### Declarations of a table module -/

open Lean Elab Command in
/-- `top_rows pfx MTf MTt Wr PA ws TP` states the thirty checks `pfx_k` of the stored rows `TP`
(by `k`) of one group, each by `decide +kernel`, and collects them as `pfx_all`. -/
elab "top_rows " pfx:ident MTf:term:max MTt:term:max Wr:term:max PA:term:max ws:term:max TP:term:max :
    command => do
  for k in [0:30] do
    let name := mkIdent (pfx.getId.appendAfter s!"_{k}")
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $name : topChk $(quote k) $MTf $MTt (List.getD (List.getD $Wr 0 []) $(quote k) [])
          (List.getD (List.getD $Wr 1 []) $(quote k) []) $PA $ws (List.getD $TP $(quote k) []) = true := by
        decide +kernel))
  let tacs ← (List.range 30).toArray.mapM fun k => do
    let name := mkIdent (pfx.getId.appendAfter s!"_{k}")
    `(tactic| exact $name)
  elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter "_all")) :
      ∀ k < 30, topChk k $MTf $MTt (List.getD (List.getD $Wr 0 []) k [])
        (List.getD (List.getD $Wr 1 []) k []) $PA $ws (List.getD $TP k []) = true := by
    intro k hk
    interval_cases k
    $[· $tacs:tactic]*))

/-- Generator of the stored rows of one group (used only through `eval%`). -/
def topGenG (rho lo hi : ℕ) (Vs : List (List ℕ)) (MTf MTt : List (List P2))
    (Wr : List (List (List (List (List ℕ))))) : List (List ℕ) :=
  (List.range 30).map fun k =>
    topGenRow k (topRows k MTf MTt ((Wr.getD 0 []).getD k []) ((Wr.getD 1 []).getD k [])
      (pnaDef rho lo hi Vs) (wsDef hi))

end Uniform2754.IncompleteTopEval
