import Alias29FastRowsProof

namespace Alias29.FastRows

theorem rp_canon {α : Type} (n : Nat) (f : Nat → α) : canon n f = f n := by
  cases n <;> rfl

theorem rp_pack_add (g h : Nat → Nat) (N : Nat) :
    acc (fun w => g w <<< (rpWidth*w)) N + acc (fun w => h w <<< (rpWidth*w)) N =
    acc (fun w => (g w + h w) <<< (rpWidth*w)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [acc]
    rw [← ih]
    simp only [Nat.shiftLeft_eq]
    ring

theorem rp_pack_cons (g : Nat → Nat) (N : Nat) :
    acc (fun w => g w <<< (rpWidth*w)) (N+1) =
    g 0 + 2^rpWidth * acc (fun w => g (w+1) <<< (rpWidth*w)) N := by
  induction N with
  | zero => simp [acc]
  | succ N ih =>
    have e1 : acc (fun w => g w <<< (rpWidth*w)) (N+1+1) =
        acc (fun w => g w <<< (rpWidth*w)) (N+1) + g (N+1) <<< (rpWidth*(N+1)) := rfl
    have e2 : acc (fun w => g (w+1) <<< (rpWidth*w)) (N+1) =
        acc (fun w => g (w+1) <<< (rpWidth*w)) N + g (N+1) <<< (rpWidth*N) := rfl
    rw [e1, e2, ih]
    simp only [Nat.shiftLeft_eq, Nat.mul_succ, pow_add]
    ring

theorem rp_shift_cons (a X : Nat) (ha : a < 2^rpWidth) : (a + 2^rpWidth * X) >>> rpWidth = X := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha,
    zero_add]

theorem rp_mod_cons (a X : Nat) (ha : a < 2^rpWidth) : (a + 2^rpWidth * X) % 2^rpWidth = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem rp_digit (g : Nat → Nat) (N j : Nat) (h : ∀ w < N, g w < 2^rpWidth) :
    rpDigit (acc (fun w => g w <<< (rpWidth*w)) N) j = if j < N then g j else 0 := by
  induction j generalizing g N with
  | zero =>
    cases N with
    | zero => simp [rpDigit, acc]
    | succ N =>
      rw [rpDigit, rp_pack_cons, Nat.mul_zero, Nat.shiftRight_zero, rp_mod_cons _ _ (h 0 (by omega))]
      simp
  | succ j ih =>
    cases N with
    | zero => simp [rpDigit, acc]
    | succ N =>
      have e : rpDigit (acc (fun w => g w <<< (rpWidth*w)) (N+1)) (j+1) =
          rpDigit (acc (fun w => g (w+1) <<< (rpWidth*w)) N) j := by
        rw [rpDigit, rpDigit, rp_pack_cons, Nat.mul_succ, Nat.add_comm (rpWidth*j), Nat.shiftRight_add,
          rp_shift_cons _ _ (h 0 (by omega))]
      rw [e, ih (fun w => g (w+1)) N (fun w hw => h (w+1) (by omega))]
      simp

theorem rp_pack_shift (g : Nat → Nat) (N : Nat) (hN : 0 < N) (h0 : g 0 < 2^rpWidth) (hl : g N = 0) :
    acc (fun w => g w <<< (rpWidth*w)) N >>> rpWidth = acc (fun w => g (w+1) <<< (rpWidth*w)) N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
  rw [rp_pack_cons, rp_shift_cons _ _ h0]
  have e : acc (fun w => g (w+1) <<< (rpWidth*w)) (M+1) =
      acc (fun w => g (w+1) <<< (rpWidth*w)) M + g (M+1) <<< (rpWidth*M) := rfl
  rw [e, hl]
  simp

theorem rp_bin_le (r f i : Nat) : bin r f i ≤ 2*f*2048 := by
  unfold bin
  split
  · exact Nat.sub_le _ _
  · exact (min_le_left _ _).trans (Nat.sub_le _ _)

theorem rp_multi_lt (b c : Nat) (hc : c < 2^24) : multi b c < 2^36 * base^12 := by
  have hbase : 2 ≤ base := by unfold base; norm_num
  have key : ∀ j, acc (fun i => bin (radix b) c i * base^i) j < 2^36 * base^j := by
    intro j
    induction j with
    | zero => simp [acc]
    | succ j ih =>
      have e : acc (fun i => bin (radix b) c i * base^i) (j+1) =
          acc (fun i => bin (radix b) c i * base^i) j + bin (radix b) c j * base^j := rfl
      have hb : bin (radix b) c j ≤ 2^36 := (rp_bin_le _ _ _).trans (by omega)
      rw [e]
      calc _ < 2^36 * base^j + 2^36 * base^j :=
            Nat.add_lt_add_of_lt_of_le ih (Nat.mul_le_mul_right _ hb)
        _ = 2 * (2^36 * base^j) := by ring
        _ ≤ base * (2^36 * base^j) := Nat.mul_le_mul_right _ hbase
        _ = 2^36 * base^(j+1) := by ring
  exact key 12

theorem rp_cnt_lt (b x y z w : Nat) : cnt b x y z w < 2^24 := by
  unfold cnt
  split
  · positivity
  · exact Nat.mod_lt _ (by unfold R; positivity)

set_option exponentiation.threshold 2000 in
theorem rp_amount_lt (b x y z w : Nat) : rpAmount b (multi b) x y z w < 2^1690 := by
  unfold rpAmount
  dsimp only
  split
  · positivity
  · rw [rp_canon]
    calc multi b (cnt b x y z w) < 2^36 * base^12 := rp_multi_lt _ _ (rp_cnt_lt ..)
      _ ≤ 2^1690 := by
        rw [show base = 2^136 from rfl, ← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by norm_num)

theorem rp_amount_top (b : Nat) (f : Nat → Nat) (x y z : Nat) : rpAmount b f x y z (cap b+2) = 0 := by
  unfold rpAmount
  dsimp only
  rw [if_pos (by omega)]

theorem rp_amount_cast (b : Nat) (f : Nat → Nat) (x y z w : Nat) :
    (rpAmount b f x y z w : Int) = amountAt b f x y z w := by
  unfold rpAmount amountAt
  dsimp only
  split_ifs <;> simp

theorem rp_even_eq (b : Nat) (f : Nat → Nat) (x y z : Nat) :
    rpEven b f x y z = acc (fun w => (rpAmount b f x y z w + rpAmount b f (x+1) (y+1) z w +
      rpAmount b f (x+1) y (z+1) w + rpAmount b f x (y+1) (z+1) w) <<< (rpWidth*w)) (cap b+2) := by
  simp only [rpEven, rpRowAt, rp_canon, rpRow, rp_pack_add]

theorem rp_odd_eq (b : Nat) (f : Nat → Nat) (x y z : Nat) :
    rpOdd b f x y z = acc (fun w => (rpAmount b f (x+1) y z w + rpAmount b f x (y+1) z w +
      rpAmount b f x y (z+1) w + rpAmount b f (x+1) (y+1) (z+1) w) <<< (rpWidth*w)) (cap b+2) := by
  simp only [rpOdd, rpRowAt, rp_canon, rpRow, rp_pack_add]

theorem rp_four_lt (a1 a2 a3 a4 : Nat) (h1 : a1 < 2^1690) (h2 : a2 < 2^1690) (h3 : a3 < 2^1690)
    (h4 : a4 < 2^1690) : a1 + a2 + a3 + a4 < 2^rpWidth := by
  have e : (2:Nat)^rpWidth = 1024 * 2^1690 := by rw [show rpWidth = 10 + 1690 from rfl, pow_add]; norm_num
  rw [e]
  generalize (2:Nat)^1690 = P at *
  omega

theorem rp_eight_lt (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) (h1 : a1 < 2^1690) (h2 : a2 < 2^1690)
    (h3 : a3 < 2^1690) (h4 : a4 < 2^1690) (h5 : a5 < 2^1690) (h6 : a6 < 2^1690) (h7 : a7 < 2^1690)
    (h8 : a8 < 2^1690) : a1 + a2 + a3 + a4 + (a5 + a6 + a7 + a8) < 2^rpWidth := by
  have e : (2:Nat)^rpWidth = 1024 * 2^1690 := by rw [show rpWidth = 10 + 1690 from rfl, pow_add]; norm_num
  rw [e]
  generalize (2:Nat)^1690 = P at *
  omega

theorem rp_plus_digit (b x y z w : Nat) (hw : w < cap b+2) :
    rpDigit (rpPlus b (multi b) x y z) w =
      (rpAmount b (multi b) x y z w + rpAmount b (multi b) (x+1) (y+1) z w +
        rpAmount b (multi b) (x+1) y (z+1) w + rpAmount b (multi b) x (y+1) (z+1) w) +
      (rpAmount b (multi b) (x+1) y z (w+1) + rpAmount b (multi b) x (y+1) z (w+1) +
        rpAmount b (multi b) x y (z+1) (w+1) + rpAmount b (multi b) (x+1) (y+1) (z+1) (w+1)) := by
  have hA := rp_amount_lt b
  rw [rpPlus, rp_even_eq, rp_odd_eq, rp_pack_shift, rp_pack_add, rp_digit, if_pos hw]
  all_goals first
    | omega
    | simp only [rp_amount_top, add_zero]
    | (apply rp_four_lt <;> apply hA)
    | (intro w _; apply rp_eight_lt <;> apply hA)

theorem rp_minus_digit (b x y z w : Nat) (hw : w < cap b+2) :
    rpDigit (rpMinus b (multi b) x y z) w =
      (rpAmount b (multi b) (x+1) y z w + rpAmount b (multi b) x (y+1) z w +
        rpAmount b (multi b) x y (z+1) w + rpAmount b (multi b) (x+1) (y+1) (z+1) w) +
      (rpAmount b (multi b) x y z (w+1) + rpAmount b (multi b) (x+1) (y+1) z (w+1) +
        rpAmount b (multi b) (x+1) y (z+1) (w+1) + rpAmount b (multi b) x (y+1) (z+1) (w+1)) := by
  have hA := rp_amount_lt b
  rw [rpMinus, rp_even_eq, rp_odd_eq, rp_pack_shift, rp_pack_add, rp_digit, if_pos hw]
  all_goals first
    | omega
    | simp only [rp_amount_top, add_zero]
    | (apply rp_four_lt <;> apply hA)
    | (intro w _; apply rp_eight_lt <;> apply hA)

theorem rp_quick (b x y z w : Nat) (hw : w < cap b+2) :
    (rpDigit (rpPlus b (multi b) x y z) w : Int) - rpDigit (rpMinus b (multi b) x y z) w =
      quickDiff b (multi b) x y z w := by
  rw [rp_plus_digit b x y z w hw, rp_minus_digit b x y z w hw]
  simp only [quickDiff, δ, rp_canon, ← rp_amount_cast]
  push_cast
  ring

theorem rp_mul (x : Int) (y : Nat) : mulTerm x y = x*y := by
  unfold mulTerm
  split <;> simp_all

theorem rp_point (b s m k a c v x y z w : Nat) (hw : w < cap b+2) :
    ((rpPos b s m k a c v (multi b) x y z w : Nat) : Int) - (rpNeg b s m k a c v (multi b) x y z w : Nat) =
      mulTerm (quickDiff b (multi b) x y z w)
        ((central b v x y z w)^k * (front s m b v x y z w)^a * (back s m b v x y z w)^c) := by
  rw [rp_mul, ← rp_quick b x y z w hw]
  unfold rpPos rpNeg
  dsimp only
  generalize rpDigit (rpPlus b (multi b) x y z) w = e
  generalize rpDigit (rpMinus b (multi b) x y z) w = o
  unfold rpWeight
  generalize (central b v x y z w)^k * (front s m b v x y z w)^a * (back s m b v x y z w)^c = P
  split_ifs with h1 h2 h2
  · obtain rfl : e = o := le_antisymm h1 h2
    simp
  · push_cast [Nat.cast_sub h1]
    ring
  · push_cast [Nat.cast_sub h2]
    ring
  · omega

theorem rp_acc_cast (g : Nat → Nat) (N : Nat) : ((acc g N : Nat) : Int) = total (fun i => (g i : Int)) N := by
  induction N with
  | zero => simp [acc, total]
  | succ N ih =>
    simp only [acc, total]
    push_cast
    rw [ih]

theorem rp_total_sub (F G : Nat → Int) (N : Nat) : total F N - total G N = total (fun i => F i - G i) N := by
  induction N with
  | zero => simp [total]
  | succ N ih =>
    simp only [total]
    rw [← ih]
    ring

theorem rp_total_congr (F G : Nat → Int) (N : Nat) (h : ∀ i < N, F i = G i) : total F N = total G N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h N (by omega)]

theorem code_eq (b s m k a c : Nat) : code b s m k a c = value b s m k a c (base^12) (multi b) := by
  simp only [code, rpValue, rpSum, value, rp_acc_cast, rp_total_sub]
  apply rp_total_congr; intro x _
  apply rp_total_congr; intro y _
  apply rp_total_congr; intro z _
  apply rp_total_congr; intro w hw
  exact rp_point b s m k a c (base^12) x y z w hw
end Alias29.FastRows

namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem mul_ok (x : ℤ) (y : ℕ) : FastRows.mulTerm x y = x*y := by
  unfold FastRows.mulTerm
  split <;> simp_all
theorem totalFast : FastRows.total = _root_.Alias29.Transform.total := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [FastRows.total,_root_.Alias29.Transform.total,ih]
theorem amountFast : FastRows.amountAt = amountAt := by
  funext b f x y z w
  rw [FastRows.amountAt,amountAt,capFast,cntFast]
  rfl
theorem diffFast : FastRows.quickDiff = quickDiff := by
  funext b f x y z w
  simp only [FastRows.quickDiff,quickDiff,amountFast]
  rfl
theorem multiFast : FastRows.multi = multi := by
  funext b f
  rw [FastRows.multi,multi,accFast]
  rfl
theorem value_ok (b s m k a c v : ℕ) (f : ℕ → ℕ) (hs : s ≤ 4) (hm : m=0 ∨ m=2) :
    FastRows.value b s m k a c v f = gridValue b f (productAt b v s m k a c) := by
  rw [← fast_eq]
  simp only [FastRows.value,fastGrid,fastProduct,capFast,totalFast,diffFast,mul_ok,central_ok,front_ok s m hs hm,back_ok s m hs hm]
theorem code_ok (b s m k a c : ℕ) (hs : s ≤ 4) (hm : m=0 ∨ m=2) :
    FastRows.code b s m k a c = code b s m k a c := by
  rw [FastRows.code_eq,multiFast,value_ok _ _ _ _ _ _ _ _ hs hm]
  rfl
#print axioms code_ok
end Short2755.Primary.RootGame.Alias29.Paths
