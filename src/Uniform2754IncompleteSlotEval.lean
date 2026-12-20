import Uniform2754IncompleteMaskEval
import Uniform2754IncompleteSlotMarks
/-!
The slot polynomials of the Incomplete suffix as tables (judeallred-f1, CH40b).

`slot` combines the repair polynomial of the slot (`marks`, outer), its generation-zero witness
(`early`) and, when the mode asks for it, the inner quarter.  Given the decoded roots of the
certificates, `slotTab` builds the table of `IncompleteMaskEval` that bounds it (`slotTab_bnd`):

* `rebaseT`: a root table (digits over `sig` in base `pp.X`) re-digitised in base `2^W` over
  `2^D · 2^(11 l)`, each digit rounded up (`cdiv`); `bnd_rebase`.
* `EoT`, `EiT`, `oneT`: `early false t`, `early true t` and `sone`, exactly.
* `addLL` and `eoMul` (multiplication by `early false t`, a shift of names and early names times
  `1 + c X`): exact, with no carry (`DigLt` tracks the digit bounds).

The roots enter only through `slotOf`, which is `slot` with its two `marks` as parameters
(`slot_eq_slotOf`).
-/
namespace Uniform2754.IncompleteSlotEval

open Finset IncompleteCells IncompletePoly2 IncompleteWordEval IncompleteSlots IncompleteSolveEval
  IncompleteSlotMarks IncompleteMaskEval

/-! ### Rounding up -/

def cdiv (x y : ℕ) : ℕ := (x + y - 1) / y

theorem le_cdiv (x y : ℕ) (hy : 0 < y) : x ≤ cdiv x y * y := by
  unfold cdiv
  have := Nat.lt_div_mul_add (a := x + y - 1) hy
  omega

theorem cdiv_le (x y : ℕ) (hy : 0 < y) : cdiv x y ≤ x := by
  unfold cdiv
  have h : (x + y - 1) / y < x + 1 := by
    rw [Nat.div_lt_iff_lt_mul hy]
    have : x ≤ x * y := Nat.le_mul_of_pos_right x hy
    rw [Nat.add_mul, one_mul]
    omega
  omega

theorem cdiv_zero (y : ℕ) : cdiv 0 y = 0 := by
  unfold cdiv
  rcases Nat.eq_zero_or_pos y with h | h
  · simp [h]
  · exact Nat.div_eq_of_lt (by omega)

/-! ### Digits with a bound -/

/-- Every cell has at most `n` digits, each below `2^k`. -/
def DigLt (T : P2) (k n : ℕ) : Prop := ∀ j e, look T j e < (2 ^ W) ^ n ∧ ∀ l, dg W (look T j e) l < 2 ^ k

theorem digLt_mono (T : P2) (k n k' n' : ℕ) (hk : k ≤ k') (hn : n ≤ n') (h : DigLt T k n) : DigLt T k' n' :=
  fun j e => ⟨lt_of_lt_of_le (h j e).1 (Nat.pow_le_pow_right (by positivity) hn),
    fun l => lt_of_lt_of_le ((h j e).2 l) (Nat.pow_le_pow_right (by norm_num) hk)⟩

theorem dg_zero_num (l : ℕ) : dg W 0 l = 0 := by unfold dg; simp

theorem dg_add' (w n A R : ℕ) (hA : A < (2 ^ w) ^ n) (hR : R < (2 ^ w) ^ n)
    (h : ∀ l, dg w A l + dg w R l < 2 ^ w) :
    A + R < (2 ^ w) ^ n ∧ ∀ l, dg w (A + R) l = dg w A l + dg w R l := by
  have e : A + R = val w (fun l => dg w A l + dg w R l) n := by
    conv_lhs => rw [← val_dg w n A hA, ← val_dg w n R hR]
    unfold IncompleteCells.val
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [add_mul]
  rw [e]
  refine ⟨val_lt w _ n h, fun l => dg_val w _ n h (fun i hi => ?_) l⟩
  rw [dg_zero_of_lt w A n i hA hi, dg_zero_of_lt w R n i hR hi]

theorem digLt_add (A B : P2) (k n : ℕ) (hk : k < W) (hA : DigLt A k n) (hB : DigLt B k n) :
    DigLt (addLL A B) (k + 1) n ∧
      ∀ j e l, dg W (look (addLL A B) j e) l = dg W (look A j e) l + dg W (look B j e) l := by
  have h2 : ∀ j e l, dg W (look A j e) l + dg W (look B j e) l < 2 ^ (k + 1) := fun j e l => by
    have := (hA j e).2 l; have := (hB j e).2 l; rw [pow_succ]; omega
  have hW : (2 : ℕ) ^ (k + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hk
  have key := fun j e => dg_add' W n _ _ (hA j e).1 (hB j e).1 (fun l => lt_of_lt_of_le (h2 j e l) hW)
  refine ⟨fun j e => ?_, fun j e l => ?_⟩
  · rw [look_addLL]
    exact ⟨(key j e).1, fun l => by rw [(key j e).2 l]; exact h2 j e l⟩
  · rw [look_addLL]; exact (key j e).2 l

theorem bnd_add (A B : P2) (f g : SPoly) (N k n : ℕ) (hk : k < W) (hA : DigLt A k n) (hB : DigLt B k n)
    (hf : Bnd A f N) (hg : Bnd B g N) : Bnd (addLL A B) (sadd f g) N := by
  intro j hj l hl e he
  unfold sadd cval
  rw [(digLt_add A B k n hk hA hB).2 j e l, Nat.cast_add, add_div]
  exact add_le_add (hf j hj l hl e he) (hg j hj l hl e he)

/-! ### Truncation -/

theorem getD_take_lt (T : P2) (N j : ℕ) (hj : j ≤ N) : (T.take (N + 1)).getD j [] = T.getD j [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by omega)]

theorem getD_take_cases (T : P2) (N j : ℕ) :
    (T.take (N + 1)).getD j [] = [] ∨ (T.take (N + 1)).getD j [] = T.getD j [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

theorem look_take (T : P2) (N j e : ℕ) (hj : j ≤ N) : look (T.take (N + 1)) j e = look T j e := by
  unfold look; rw [getD_take_lt T N j hj]

theorem look_take_le (T : P2) (N j e : ℕ) :
    look (T.take (N + 1)) j e = 0 ∨ look (T.take (N + 1)) j e = look T j e := by
  unfold look
  rcases getD_take_cases T N j with h | h <;> rw [h]
  · left; simp
  · right; rfl

theorem bnd_take (T : P2) (f : SPoly) (N : ℕ) (h : Bnd T f N) : Bnd (T.take (N + 1)) f N := by
  intro j hj l hl e he
  unfold cval
  rw [look_take T N j e hj]
  exact h j hj l hl e he

theorem digLt_take (T : P2) (k n N : ℕ) (h : DigLt T k n) : DigLt (T.take (N + 1)) k n := by
  intro j e
  rcases look_take_le T N j e with h0 | h1
  · rw [h0]; exact ⟨by positivity, fun l => by rw [dg_zero_num]; positivity⟩
  · rw [h1]; exact h j e

/-! ### Re-digitising a root table -/

/-- The digits of `N` in base `X`, each times `2^D / FL` rounded up, in base `2^W` (`f` digits). -/
def rbN (X FL : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, N => if N = 0 then 0 else cdiv (N % X * 2 ^ D) FL + 2 ^ W * rbN X FL f (N / X)

theorem rbN_spec (X FL : ℕ) (hX : 0 < X) (hFL : 0 < FL) (hc : X * 2 ^ D ≤ 2 ^ W) (f : ℕ) :
    ∀ N, rbN X FL f N < (2 ^ W) ^ f ∧
      ∀ l, dg W (rbN X FL f N) l = if l < f then cdiv (N / X ^ l % X * 2 ^ D) FL else 0 := by
  have hW : 0 < 2 ^ W := by positivity
  induction f with
  | zero => intro N; simp [rbN, dg_zero_num]
  | succ f ih =>
    intro N
    by_cases hN : N = 0
    · subst hN
      simp only [rbN, if_true, Nat.zero_div, Nat.zero_mod, zero_mul, cdiv_zero, dg_zero_num]
      exact ⟨by positivity, fun l => by split_ifs <;> rfl⟩
    · simp only [rbN, if_neg hN]
      set c := cdiv (N % X * 2 ^ D) FL with hcdef
      have hc' : c < 2 ^ W := by
        calc c ≤ N % X * 2 ^ D := cdiv_le _ _ hFL
          _ < X * 2 ^ D := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hX) (by positivity)
          _ ≤ 2 ^ W := hc
      obtain ⟨h1, h2⟩ := ih (N / X)
      refine ⟨?_, fun l => ?_⟩
      · calc c + 2 ^ W * rbN X FL f (N / X) < 2 ^ W + 2 ^ W * rbN X FL f (N / X) := by omega
          _ = 2 ^ W * (rbN X FL f (N / X) + 1) := by ring
          _ ≤ 2 ^ W * (2 ^ W) ^ f := Nat.mul_le_mul_left _ h1
          _ = (2 ^ W) ^ (f + 1) := by rw [pow_succ']
      · cases l with
        | zero =>
          unfold dg
          rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc', if_pos (by omega),
            pow_zero, Nat.div_one]
        | succ l =>
          rw [dg_succ, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hc', zero_add, h2 l]
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          split_ifs <;> first | rfl | omega

/-- A root table re-digitised: rows `j ≤ N`. -/
def rebaseT (X FL N : ℕ) (P : P2) : P2 := (P.take (N + 1)).map (List.map (rbN X FL 29))

theorem rbN_zero (X FL f : ℕ) : rbN X FL f 0 = 0 := by cases f <;> simp [rbN]

theorem look_rebaseT (X FL N : ℕ) (P : P2) (j e : ℕ) :
    look (rebaseT X FL N P) j e = rbN X FL 29 (look (P.take (N + 1)) j e) := by
  unfold rebaseT look
  rw [getD_map0 _ _ j [] [] rfl, getD_map0 _ _ e 0 0 (rbN_zero X FL 29)]

theorem bnd_rebase (pp : Par) (hL : 0 < pp.Lv) (hX : 0 < pp.X) (hc : pp.X * 2 ^ D ≤ 2 ^ W) (N : ℕ)
    (P : P2) : Bnd (rebaseT pp.X (Nat.factorial 28 * pp.Lv) N P) (rootPoly pp 28 P) N := by
  intro j hj l hl e he
  have hFL : 0 < Nat.factorial 28 * pp.Lv := Nat.mul_pos (Nat.factorial_pos _) hL
  unfold rootPoly cval
  rw [look_rebaseT, look_take P N j e hj, (rbN_spec pp.X _ hX hFL hc 29 _).2 l]
  split_ifs with h1 h2
  · set d := look P j e / pp.X ^ l % pp.X
    have key := le_cdiv (d * 2 ^ D) _ hFL
    rw [div_le_div_iff₀ (by unfold sig; positivity) (by positivity)]
    unfold sig
    have : d * (2 ^ D * 2 ^ (11 * l)) ≤ cdiv (d * 2 ^ D) (Nat.factorial 28 * pp.Lv) *
        (Nat.factorial 28 * 2 ^ (11 * l) * pp.Lv) := by
      calc d * (2 ^ D * 2 ^ (11 * l)) = d * 2 ^ D * 2 ^ (11 * l) := by ring
        _ ≤ cdiv (d * 2 ^ D) (Nat.factorial 28 * pp.Lv) * (Nat.factorial 28 * pp.Lv) * 2 ^ (11 * l) :=
          Nat.mul_le_mul_right _ key
        _ = _ := by ring
    exact_mod_cast this
  all_goals first | omega | positivity

theorem digLt_rebase (X FL N : ℕ) (P : P2) (k : ℕ) (hX : 0 < X) (hFL : 0 < FL) (hk : k ≤ W)
    (hc : X * 2 ^ D ≤ 2 ^ k) : DigLt (rebaseT X FL N P) k 29 := by
  intro j e
  have hcW : X * 2 ^ D ≤ 2 ^ W := le_trans hc (Nat.pow_le_pow_right (by norm_num) hk)
  obtain ⟨h1, h2⟩ := rbN_spec X FL hX hFL hcW 29 (look (P.take (N + 1)) j e)
  rw [look_rebaseT]
  refine ⟨h1, fun l => ?_⟩
  rw [h2 l]
  split_ifs
  · calc cdiv _ FL ≤ _ := cdiv_le _ _ hFL
      _ < X * 2 ^ D := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hX) (by positivity)
      _ ≤ 2 ^ k := hc
  · positivity

/-! ### The early witnesses and the unit -/

/-- `sone`. -/
def oneT : P2 := [[2 ^ D]]

/-- `early false t`: digits `2^D` and `2^(D + 11 - s)` with `s = 9 - (t - 35)`. -/
def EoT (t : ℕ) : P2 := [[], [0, 2 ^ D + 2 ^ (D + 11 - (9 - (t - 35))) * 2 ^ W]]

/-- `early true t`: digits `3 · 2^(D-1)` and `12 · 2^D`. -/
def EiT : P2 := [[], [0, 3 * 2 ^ (D - 1) + 12 * 2 ^ D * 2 ^ W]]

/-- A cell `(1, 1)` with two digits. -/
theorem look_two (u v j e : ℕ) : look [[], [0, u + v * 2 ^ W]] j e = if j = 1 ∧ e = 1 then u + v * 2 ^ W else 0 := by
  unfold look
  rcases j with _ | _ | j
  · rw [if_neg (by omega), List.getD_cons_zero, List.getD_nil]
  · rcases e with _ | _ | e
    · rw [if_neg (by omega), List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_zero]
    · rw [if_pos (by omega), List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_succ,
        List.getD_cons_zero]
    · rw [if_neg (by omega), List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_succ,
        List.getD_cons_succ, List.getD_nil]
  · rw [if_neg (by omega), List.getD_cons_succ, List.getD_cons_succ, List.getD_nil, List.getD_nil]

theorem dg_two (u v : ℕ) (hu : u < 2 ^ W) (hv : v < 2 ^ W) (l : ℕ) :
    dg W (u + v * 2 ^ W) l = if l = 0 then u else if l = 1 then v else 0 := by
  have e : u + v * 2 ^ W = IncompleteCells.val W (fun l => if l = 0 then u else if l = 1 then v else 0) 2 := by
    unfold IncompleteCells.val
    rw [sum_range_succ, sum_range_succ, sum_range_zero]
    dsimp only
    rw [if_pos rfl, if_neg one_ne_zero, if_pos rfl, pow_zero, pow_one, mul_one, zero_add]
  rw [e, dg_val W _ 2 (fun l => by split_ifs <;> first | assumption | positivity)
    (fun l hl => by rw [if_neg (by omega), if_neg (by omega)])]

theorem D_le : 2 ^ (D + 12) ≤ 2 ^ (W - 9) := Nat.pow_le_pow_right (by norm_num) (by rw [D_eq, W_eq]; norm_num)

theorem digLt_two (u v k : ℕ) (hu : u < 2 ^ k) (hv : v < 2 ^ k) (hk : k ≤ W) :
    DigLt [[], [0, u + v * 2 ^ W]] k 2 := by
  have hkW : (2 : ℕ) ^ k ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hk
  intro j e
  rw [look_two]
  split_ifs
  · refine ⟨?_, fun l => ?_⟩
    · have hu' := lt_of_lt_of_le hu hkW
      have hv' := lt_of_lt_of_le hv hkW
      calc u + v * 2 ^ W < 2 ^ W + v * 2 ^ W := by omega
        _ = (v + 1) * 2 ^ W := by ring
        _ ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul_right _ hv'
        _ = (2 ^ W) ^ 2 := by rw [pow_two]
    · rw [dg_two u v (lt_of_lt_of_le hu hkW) (lt_of_lt_of_le hv hkW)]
      split_ifs <;> first | assumption | positivity
  · exact ⟨by positivity, fun l => by rw [dg_zero_num]; positivity⟩

theorem pow_lt_W (k : ℕ) (hk : k < 640) : (2 : ℕ) ^ k < 2 ^ W := by
  rw [W_eq]; exact Nat.pow_lt_pow_right (by norm_num) hk

theorem look_one (x j e : ℕ) : look [[x]] j e = if j = 0 ∧ e = 0 then x else 0 := by
  unfold look
  rcases j with _ | j
  · rcases e with _ | e
    · rw [if_pos (by omega), List.getD_cons_zero, List.getD_cons_zero]
    · rw [if_neg (by omega), List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  · rw [if_neg (by omega), List.getD_cons_succ, List.getD_nil, List.getD_nil]

theorem dg_one (u : ℕ) (hu : u < 2 ^ W) (l : ℕ) : dg W u l = if l = 0 then u else 0 := by
  have := dg_two u 0 hu (by positivity) l
  rw [zero_mul, add_zero] at this
  rw [this]
  split_ifs <;> rfl

theorem bnd_oneT (N : ℕ) : Bnd oneT sone N := by
  intro j _ l _ e _
  unfold sone cval oneT
  rw [look_one]
  by_cases h : j = 0 ∧ l = 0 ∧ e = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, dg_one _ (pow_lt_W D (by rw [D_eq]; norm_num)), if_pos rfl]
    rw [mul_zero, pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  · rw [if_neg h]; positivity

theorem half_pow (s : ℕ) (hs : s ≤ 11) :
    ((2 ^ (D + 11 - s) : ℕ) : ℚ≥0) / (2 ^ D * 2 ^ (11 * 1)) = 2⁻¹ ^ s := by
  rw [div_eq_iff (by positivity), inv_pow, mul_one]
  have h : (2 : ℚ≥0) ^ D * 2 ^ 11 = 2 ^ (D + 11 - s) * 2 ^ s := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [h, Nat.cast_pow, Nat.cast_ofNat, mul_comm ((2 : ℚ≥0) ^ s)⁻¹, mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]

theorem bnd_EoT (t N : ℕ) : Bnd (EoT t) (early false t) N := by
  intro j _ l _ e _
  have s9 : 9 - (t - 35) ≤ 11 := by omega
  unfold early cval EoT
  rw [look_two]
  by_cases h : j = 1 ∧ e = 1
  · rw [if_pos h, if_pos h, dg_two _ _ (pow_lt_W D (by rw [D_eq]; norm_num))
      (pow_lt_W _ (by rw [D_eq]; omega))]
    simp only [Bool.false_eq_true, if_false]
    split_ifs with h0 h1
    · subst h0
      rw [mul_zero, pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    · subst h1; rw [half_pow _ s9]
    · positivity
  · rw [if_neg h, if_neg h]; positivity

theorem bnd_EiT (t N : ℕ) : Bnd EiT (early true t) N := by
  intro j _ l _ e _
  unfold early cval EiT
  rw [look_two]
  by_cases h : j = 1 ∧ e = 1
  · rw [if_pos h, if_pos h, dg_two _ _ (lt_of_lt_of_le (by rw [D_eq]; norm_num) (pow_lt_W 70 (by norm_num)).le)
      (lt_of_lt_of_le (by rw [D_eq]; norm_num) (pow_lt_W 70 (by norm_num)).le)]
    simp only [if_true]
    split_ifs with h0 h1
    · subst h0
      rw [D_eq]; norm_num
    · subst h1
      rw [D_eq]; norm_num
    · positivity
  · rw [if_neg h, if_neg h]; positivity

theorem digLt_EoT (t : ℕ) : DigLt (EoT t) (W - 9) 2 :=
  digLt_two _ _ _ (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) D_le)
    (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) D_le) (Nat.sub_le _ _)

theorem digLt_EiT : DigLt EiT (W - 9) 2 :=
  digLt_two _ _ _ (lt_of_lt_of_le (by rw [D_eq]; norm_num) D_le)
    (lt_of_lt_of_le (by rw [D_eq]; norm_num) D_le) (Nat.sub_le _ _)

/-! ### Multiplication by `early false t` -/

/-- Shift names and early names by one and multiply the numbers by `1 + c X`. -/
def eoMul (c : ℕ) (Y : P2) : P2 := shiftJ2 1 (shiftE2 1 (scale2 (1 + c * 2 ^ W) Y))

theorem look_eoMul (c : ℕ) (Y : P2) (j e : ℕ) :
    look (eoMul c Y) j e = if 1 ≤ j then (if 1 ≤ e then (1 + c * 2 ^ W) * look Y (j - 1) (e - 1) else 0) else 0 := by
  unfold eoMul
  rw [look_shiftJ2]
  by_cases hj : 1 ≤ j
  · rw [if_pos hj, if_pos hj, look_shiftE2]
    by_cases he : 1 ≤ e
    · rw [if_pos he, if_pos he, look_scale2]
    · rw [if_neg he, if_neg he]
  · rw [if_neg hj, if_neg hj]

theorem dg_eo (x c k n : ℕ) (hx : x < (2 ^ W) ^ n) (hd : ∀ l, dg W x l < 2 ^ k) (hc : c ≤ 8)
    (hk : k + 4 ≤ W) :
    (1 + c * 2 ^ W) * x < (2 ^ W) ^ (n + 1) ∧
      ∀ l, dg W ((1 + c * 2 ^ W) * x) l = dg W x l + (if l = 0 then 0 else c * dg W x (l - 1)) := by
  set f : ℕ → ℕ := fun l => dg W x l + (if l = 0 then 0 else c * dg W x (l - 1)) with hf
  have hx1 : x < (2 ^ W) ^ (n + 1) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by positivity) (by omega))
  have e : (1 + c * 2 ^ W) * x = IncompleteCells.val W f (n + 1) := by
    have e1 : x = IncompleteCells.val W (dg W x) (n + 1) := (val_dg W (n + 1) x hx1).symm
    have e2 : c * 2 ^ W * x = IncompleteCells.val W (fun l => if l = 0 then 0 else c * dg W x (l - 1)) (n + 1) := by
      conv_lhs => rw [← val_dg W n x hx]
      unfold IncompleteCells.val
      rw [sum_range_succ']
      dsimp only
      rw [if_pos rfl, zero_mul, add_zero, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [if_neg (by omega), Nat.add_sub_cancel, pow_succ]
      ring
    rw [add_mul, one_mul, e2]
    nth_rewrite 1 [e1]
    unfold IncompleteCells.val
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [hf]
    dsimp only
    rw [add_mul]
  have hb : ∀ l, f l < 2 ^ W := by
    intro l
    have h1 := hd l
    have h2 : (if l = 0 then 0 else c * dg W x (l - 1)) ≤ 8 * 2 ^ k := by
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.mul_le_mul hc (le_of_lt (hd _))
    calc f l < 2 ^ k + 8 * 2 ^ k := by rw [hf]; dsimp only; omega
      _ ≤ 2 ^ (k + 4) := by rw [pow_add]; omega
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hk
  rw [e]
  refine ⟨val_lt W f _ hb, fun l => dg_val W f (n + 1) hb (fun i hi => ?_) l⟩
  rw [hf]
  dsimp only
  rw [dg_zero_of_lt W x n i hx (by omega), if_neg (by omega), dg_zero_of_lt W x n (i - 1) hx (by omega),
    mul_zero, add_zero]

theorem digLt_eo (c : ℕ) (Y : P2) (k n : ℕ) (hc : c ≤ 8) (hk : k + 4 ≤ W) (hY : DigLt Y k n) :
    DigLt (eoMul c Y) (k + 4) (n + 1) := by
  intro j e
  rw [look_eoMul]
  split_ifs
  · obtain ⟨h1, h2⟩ := dg_eo _ c k n (hY _ _).1 (hY _ _).2 hc hk
    refine ⟨h1, fun l => ?_⟩
    rw [h2 l]
    have := (hY (j - 1) (e - 1)).2 l
    have h3 : (if l = 0 then 0 else c * dg W (look Y (j - 1) (e - 1)) (l - 1)) ≤ 8 * 2 ^ k := by
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.mul_le_mul hc (le_of_lt ((hY _ _).2 _))
    rw [pow_add]; omega
  all_goals exact ⟨by positivity, fun l => by rw [dg_zero_num]; positivity⟩

/-- `smul` by the outer early witness, in closed form. -/
theorem smul_early (t : ℕ) (y : SPoly) (j l e : ℕ) :
    smul (early false t) y j l e = if 1 ≤ j ∧ 1 ≤ e then
      y (j - 1) l (e - 1) + (if 1 ≤ l then 2⁻¹ ^ (9 - (t - 35)) * y (j - 1) (l - 1) (e - 1) else 0) else 0 := by
  unfold smul early
  simp only [Bool.false_eq_true, if_false]
  set G : ℕ → ℚ≥0 := fun l1 => if l1 = 0 then 1 else if l1 = 1 then 2⁻¹ ^ (9 - (t - 35)) else 0 with hG
  have hsum : ∀ j1 l1 e1 : ℕ, (if j1 = 1 ∧ e1 = 1 then G l1 else 0) * y (j - j1) (l - l1) (e - e1)
      = if j1 = 1 then (if e1 = 1 then G l1 * y (j - 1) (l - l1) (e - 1) else 0) else 0 := by
    intro j1 l1 e1
    by_cases h1 : j1 = 1 <;> by_cases h2 : e1 = 1
    · subst h1; subst h2; simp
    all_goals simp [h1, h2]
  simp only [hG] at hsum
  simp only [hsum]
  by_cases hj : 1 ≤ j ∧ 1 ≤ e
  · rw [if_pos hj]
    rw [sum_eq_single 1 (fun b _ hb => by simp [hb]) (fun h => absurd (mem_range.mpr (by omega)) h)]
    simp only [if_true]
    rw [sum_comm]
    rw [sum_eq_single 1 (fun b _ hb => by simp [hb]) (fun h => absurd (mem_range.mpr (by omega)) h)]
    simp only [if_true]
    rcases l with _ | l
    · simp
    · rw [sum_range_succ', sum_range_succ']
      rw [sum_eq_zero (fun k _ => by simp)]
      simp only [if_pos (show 1 ≤ l + 1 by omega)]
      simp [add_comm]
  · rw [if_neg hj]
    refine sum_eq_zero fun j1 hj1 => sum_eq_zero fun l1 _ => sum_eq_zero fun e1 he1 => ?_
    rw [mem_range] at hj1 he1
    by_cases h1 : j1 = 1
    · by_cases h2 : e1 = 1
      · exfalso; apply hj; omega
      · rw [if_pos h1, if_neg h2]
    · rw [if_neg h1]

theorem bnd_eo (t : ℕ) (ht : t ≤ 36) (Y : P2) (f : SPoly) (N k n : ℕ) (hY : Bnd Y f N)
    (hd : DigLt Y k n) (hk : k + 4 ≤ W) :
    Bnd (eoMul (2 ^ (11 - (9 - (t - 35)))) Y) (smul (early false t) f) N := by
  intro j hj l hl e he
  have hc : 2 ^ (11 - (9 - (t - 35))) ≤ 8 := by
    calc 2 ^ (11 - (9 - (t - 35))) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 := by norm_num
  rw [smul_early]
  unfold cval
  rw [look_eoMul]
  by_cases h : 1 ≤ j ∧ 1 ≤ e
  · rw [if_pos h, if_pos h.1, if_pos h.2, (dg_eo _ _ k n (hd _ _).1 (hd _ _).2 hc hk).2 l, Nat.cast_add,
      add_div]
    refine add_le_add (hY (j - 1) (by omega) l hl (e - 1) (by omega)) ?_
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, if_neg (by omega), Nat.cast_mul]
      have e1 : ((2 ^ (11 - (9 - (t - 35))) : ℕ) : ℚ≥0) * (dg W (look Y (j - 1) (e - 1)) (l - 1) : ℚ≥0)
          / (2 ^ D * 2 ^ (11 * l)) = 2⁻¹ ^ (9 - (t - 35)) *
            ((dg W (look Y (j - 1) (e - 1)) (l - 1) : ℚ≥0) / (2 ^ D * 2 ^ (11 * (l - 1)))) := by
        have hl1 : 11 * l = 11 * (l - 1) + 11 := by omega
        rw [hl1, pow_add, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
        have h2s : (2 : ℚ≥0) ^ 11 = 2 ^ (11 - (9 - (t - 35))) * 2 ^ (9 - (t - 35)) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [h2s]
        field_simp
      rw [e1]
      exact mul_le_mul' le_rfl (hY (j - 1) (by omega) (l - 1) (by omega) (e - 1) (by omega))
    · rw [if_neg h1]; positivity
  · rw [if_neg h]
    positivity

/-! ### The slot table -/

/-- `slot` with its two `marks` as parameters. -/
def slotOf (mo mi : Option SPoly) (mode : Bool) (i t : ℕ) : SPoly :=
  match mo with
  | none => sone
  | some rest =>
    if mode ∧ i < 4 then
      match mi with
      | none => sadd rest (early false t)
      | some inner => sadd rest (smul (early false t) (sadd inner (early true t)))
    else sadd rest (early false t)

theorem slot_eq_slotOf (capf : ℕ → ℕ → ℕ → ℕ) (penalty : ℚ≥0) (mode : Bool) (i t q p : ℕ) :
    slot capf penalty mode i t q p
      = slotOf (marks capf penalty false i t q p) (marks capf penalty true i t q p) mode i t := by
  unfold slot slotOf
  rfl

/-- The table of a slot from its decoded roots, rows `j ≤ N`. -/
def slotTab (o inn : Option (Par × P2)) (mode : Bool) (i t N : ℕ) : P2 :=
  match o with
  | none => oneT
  | some (pp, P) =>
    let R := rebaseT pp.X (Nat.factorial 28 * pp.Lv) N P
    if mode ∧ i < 4 then
      match inn with
      | none => (addLL R (EoT t)).take (N + 1)
      | some (pp', P') =>
        (addLL R (eoMul (2 ^ (11 - (9 - (t - 35))))
          (addLL (rebaseT pp'.X (Nat.factorial 28 * pp'.Lv) N P') EiT))).take (N + 1)
    else (addLL R (EoT t)).take (N + 1)

/-- The side conditions of a decoded root. -/
def PartOk (c : Option (Par × P2)) : Prop :=
  ∀ pp P, c = some (pp, P) → 0 < pp.Lv ∧ 0 < pp.X ∧ pp.X * 2 ^ D ≤ 2 ^ (W - 9)

theorem W9 : W - 9 < W := by rw [W_eq]; norm_num

/-- **The slot table bounds the slot.** -/
theorem slotTab_bnd (o inn : Option (Par × P2)) (ho : PartOk o) (hi : PartOk inn) (mode : Bool)
    (i t N : ℕ) (ht : t ≤ 36) :
    Bnd (slotTab o inn mode i t N)
      (slotOf (o.map fun c => rootPoly c.1 28 c.2) (inn.map fun c => rootPoly c.1 28 c.2) mode i t) N := by
  have hW9 : W - 9 ≤ W := Nat.sub_le _ _
  have hWW : (2 : ℕ) ^ (W - 9) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW9
  rcases o with _ | ⟨pp, P⟩
  · exact bnd_oneT N
  · obtain ⟨hL, hX, hc⟩ := ho pp P rfl
    have hR := bnd_rebase pp hL hX (le_trans hc hWW) N P
    have hRd := digLt_rebase pp.X (Nat.factorial 28 * pp.Lv) N P (W - 9) hX
      (Nat.mul_pos (Nat.factorial_pos _) hL) hW9 hc
    have caseA : Bnd ((addLL (rebaseT pp.X (Nat.factorial 28 * pp.Lv) N P) (EoT t)).take (N + 1))
        (sadd (rootPoly pp 28 P) (early false t)) N :=
      bnd_take _ _ N (bnd_add _ _ _ _ N (W - 9) 29 W9 hRd
        (digLt_mono _ _ _ _ _ le_rfl (by norm_num) (digLt_EoT t)) hR (bnd_EoT t N))
    unfold slotTab slotOf
    simp only [Option.map_some]
    split_ifs with hm
    · rcases inn with _ | ⟨pp', P'⟩
      · exact caseA
      · obtain ⟨hL', hX', hc'⟩ := hi pp' P' rfl
        have hR' := bnd_rebase pp' hL' hX' (le_trans hc' hWW) N P'
        have hRd' := digLt_rebase pp'.X (Nat.factorial 28 * pp'.Lv) N P' (W - 9) hX'
          (Nat.mul_pos (Nat.factorial_pos _) hL') hW9 hc'
        have hY := bnd_add _ _ _ _ N (W - 9) 29 W9 hRd'
          (digLt_mono _ _ _ _ _ le_rfl (by norm_num) digLt_EiT) hR' (bnd_EiT t N)
        have hYd := (digLt_add _ _ (W - 9) 29 W9 hRd'
          (digLt_mono _ _ _ _ _ le_rfl (by norm_num) digLt_EiT)).1
        have hk : W - 9 + 1 + 4 ≤ W := by rw [W_eq]; norm_num
        have hE := bnd_eo t ht _ _ N (W - 9 + 1) 29 hY hYd hk
        have hEd := digLt_eo (2 ^ (11 - (9 - (t - 35)))) _ (W - 9 + 1) 29
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num : 2 ^ 3 ≤ 8)) hk hYd
        have hk2 : W - 9 + 1 + 4 < W := by rw [W_eq]; norm_num
        exact bnd_take _ _ N (bnd_add _ _ _ _ N (W - 9 + 1 + 4) (29 + 1) hk2
          (digLt_mono _ _ _ _ _ (by omega) (by omega) hRd) hEd hR hE)
    · exact caseA

#print axioms slotTab_bnd

end Uniform2754.IncompleteSlotEval
