import LateDirectPoly29Proof

/-! Polynomial-evaluation bridge from `LateDirectPoly29Core` (`checkTables04`, `checkTables5`)
to `Certified Bank.detailTable`, `Pooled Bank.poolTable`, and `FormulaRows` `count`. -/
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

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

/-! ### 1. Linear factor evaluation lemmas -/

theorem evalPoly_resOp (R : Nat) (m lo : Bool) (b : Nat) (p0 p1 : Int) (P : Nat) (p : Poly)
    (hP : p0 + p1 * (R : Int) = (P : Int)) :
    evalPoly (R : Int) (resOp m lo (gridRadix b) p0 p1 p) =
      evalPoly (R : Int) p * (PairLite.reserve m lo b P : Int) := by
  have hr : gridRadix b = FastRows.radix b := rfl
  cases m <;> cases lo
  · simp [resOp, PairLite.reserve, evalPoly_scale]; ring
  · simp [resOp, PairLite.reserve, evalPoly_scale]; ring
  · simp only [resOp, PairLite.reserve, hr, if_true, if_false, evalPoly_mulLin, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat]
    have hmul : (128 * (FastRows.radix b : Int) * (16 * (FastRows.radix b : Int) + p0) +
        128 * (FastRows.radix b : Int) * p1 * (R : Int)) =
        128 * (FastRows.radix b : Int) * (16 * (FastRows.radix b : Int) + (P : Int)) := by
      rw [← hP]; ring
    rw [hmul]
  · simp [resOp, PairLite.reserve, evalPoly]

theorem evalPoly_resOpVec (R : Nat) (m lo : Bool) (b : Nat) (p0 p1 : Int) (P : Nat)
    (v : PolyVec) (k : Nat) (hP : p0 + p1 * (R : Int) = (P : Int)) :
    evalPoly (R : Int) ((resOpVec m lo (gridRadix b) p0 p1 v).getD k []) =
      evalPoly (R : Int) (v.getD k []) * (PairLite.reserve m lo b P : Int) := by
  have hr : gridRadix b = FastRows.radix b := rfl
  cases m <;> cases lo
  · simp [resOpVec, PairLite.reserve, getD_scaleVec]; ring
  · simp [resOpVec, PairLite.reserve, getD_scaleVec]; ring
  · simp only [resOpVec, PairLite.reserve, hr, if_true, if_false, getD_mulLinVec, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat]
    have hmul : (128 * (FastRows.radix b : Int) * (16 * (FastRows.radix b : Int) + p0) +
        128 * (FastRows.radix b : Int) * p1 * (R : Int)) =
        128 * (FastRows.radix b : Int) * (16 * (FastRows.radix b : Int) + (P : Int)) := by
      rw [← hP]; ring
    rw [hmul]
  · simp [resOpVec, PairLite.reserve, evalPoly]

theorem gridStarts_eq (u b : Nat) : gridStarts u b = PairLite.starts u b := rfl
theorem fallNat_eq (n k : Nat) : fallNat n k = PairLite.fall n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fallNat, PairLite.fall, ih]

theorem chooseNat_eq : ∀ d < 29, ∀ e < 29, chooseNat d e = Nat.choose d e := by
  decide

/-! ### 2. `checkPolyLe`, `checkDetailGo`, `checkPoolK`, `checkPoolD` extraction -/

theorem checkPolyLe_go_ok (T : Bank.Table) (pos len : Nat) :
    ∀ (s0 : Nat) (p : Poly),
      checkPolyLe.go T pos len s0 p = true →
      ∀ s, s0 ≤ s → s < len → 0 ≤ p.getD (s - s0) 0 ∧ (p.getD (s - s0) 0).toNat ≤ Bank.read T pos s
  | s0, [], _, s, _, _ => by simp
  | s0, x :: xs, h, s, hs0, hslen => by
    unfold checkPolyLe.go at h
    split_ifs at h with hge
    · omega
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases heq : s = s0
      · subst heq; simpa using h.1
      · have hgt : s0 + 1 ≤ s := by omega
        have hsub : s - s0 = (s - (s0 + 1)) + 1 := by omega
        rw [hsub, List.getD_cons_succ]
        exact checkPolyLe_go_ok T pos len (s0 + 1) xs h.2 s hgt hslen

theorem checkPolyLe_ok {T : Bank.Table} {pos len : Nat} {p : Poly}
    (h : checkPolyLe T pos p len = true) :
    ∀ s < len, 0 ≤ p.getD s 0 ∧ (p.getD s 0).toNat ≤ Bank.read T pos s := fun s hs => by
  simpa using checkPolyLe_go_ok T pos len 0 p h s (Nat.zero_le s) hs

theorem getD_tail_eq {α : Type} (xs : List α) (k : Nat) (d : α) :
    xs.tail.getD k d = xs.getD (k + 1) d := by
  cases xs <;> simp

theorem headD_eq_getD0 {α : Type} (xs : List α) (d : α) :
    xs.headD d = xs.getD 0 d := by
  cases xs <;> simp

theorem checkDetailGo_ok (Tdet : Bank.Table) (f e l : Nat) (inc : Bool) :
    ∀ (rem k0 : Nat) (ef of_ et ot : PolyVec),
      checkDetailGo Tdet f e l inc rem k0 ef of_ et ot = true →
      ∀ k, k0 ≤ k → k < k0 + rem →
        checkPolyLe Tdet (Bank.fine f k e l inc false 0) (ef.getD (k - k0) []) (k + e + l + 1) = true ∧
        checkPolyLe Tdet (Bank.fine f k e l inc false 2) (of_.getD (k - k0) []) (k + e + l + 1) = true ∧
        checkPolyLe Tdet (Bank.fine f k e l inc true 0) (et.getD (k - k0) []) (k + e + l + 1) = true ∧
        checkPolyLe Tdet (Bank.fine f k e l inc true 2) (ot.getD (k - k0) []) (k + e + l + 1) = true
  | 0, _, _, _, _, _, _, _, hk0, hk1 => by omega
  | rem + 1, k0, ef, of_, et, ot, h, k, hk0, hk1 => by
    unfold checkDetailGo at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : k = k0
    · subst heq
      simpa [headD_eq_getD0] using ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · have ih := checkDetailGo_ok Tdet f e l inc rem (k0 + 1) ef.tail of_.tail et.tail ot.tail
        h.2 k (by omega) (by omega)
      have hsub : k - k0 = (k - (k0 + 1)) + 1 := by omega
      simpa [hsub, getD_tail_eq] using ih

theorem checkPoolK_ok (Tpool : Bank.Table) (f d : Nat) (inc : Bool) :
    ∀ (rem k0 : Nat) (pf pt : PolyVec),
      checkPoolK Tpool f d inc rem k0 pf pt = true →
      ∀ k, k0 ≤ k → k < k0 + rem →
        checkPolyLe Tpool (Bank.pool f k d inc false) (pf.getD (k - k0) []) (k + d + 1) = true ∧
        checkPolyLe Tpool (Bank.pool f k d inc true) (pt.getD (k - k0) []) (k + d + 1) = true
  | 0, _, _, _, _, _, hk0, hk1 => by omega
  | rem + 1, k0, pf, pt, h, k, hk0, hk1 => by
    unfold checkPoolK at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : k = k0
    · subst heq
      simpa [headD_eq_getD0] using ⟨h.1.1, h.1.2⟩
    · have ih := checkPoolK_ok Tpool f d inc rem (k0 + 1) pf.tail pt.tail h.2 k (by omega) (by omega)
      have hsub : k - k0 = (k - (k0 + 1)) + 1 := by omega
      simpa [hsub, getD_tail_eq] using ih

theorem checkPoolD_ok (Tpool : Bank.Table) (f : Nat) (inc : Bool) (poolF poolT : List PolyVec) :
    ∀ (rem d0 : Nat),
      checkPoolD Tpool f inc poolF poolT rem d0 = true →
      ∀ d, d0 ≤ d → d < d0 + rem →
        checkPoolK Tpool f d inc (29 - d) 0 (poolF.getD d []) (poolT.getD d []) = true
  | 0, _, _, _, hd0, hd1 => by omega
  | rem + 1, d0, h, d, hd0, hd1 => by
    unfold checkPoolD at h
    rw [Bool.and_eq_true] at h
    by_cases heq : d = d0
    · subst heq; exact h.1
    · exact checkPoolD_ok Tpool f inc poolF poolT rem (d0 + 1) h.2 d (by omega) (by omega)

/-! ### 3. Algebraic correspondence of `BoxPoly29` with `PairLite.calcSum` and `channelEval` -/

private def mask4 (a0 a1 a2 a3 : Bool) : Masks.Mask :=
  fun j => if j.val = 0 then a0 else if j.val = 1 then a1 else if j.val = 2 then a2 else a3

private theorem natCode_eq_calcSum (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat)
    (i a c r o : Bool) :
    (natCode u b k n (fromBits (mask4 i a c r)) v (fromBits (mask4 a c r o)) R : Int) =
      PairLite.calcSum u b k n v R (mask4 i a c r) (mask4 a c r o) := by
  rw [natLift, rankEvalEq, sumLite]
  simp [fromBits]

private theorem total_eq_sum (f : Nat → Int) (m : Nat) :
    FastRows.total f m = ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp [FastRows.total]
  | succ m ih => rw [FastRows.total, ih, sum_range_succ]

private theorem pairLite_calcSum_expand (u b k e l : Nat) (v : Bool) (R : Nat)
    (i a c r o : Bool) :
    PairLite.calcSum u b k (lanes e l) v R (mask4 i a c r) (mask4 a c r o) =
      let m := mask4 i a c r
      let d := mask4 a c r o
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
  have hcap : FastRows.cap b + 2 ≤ 10 := by
    change Paths.cap b + 2 ≤ 10; have := cap_le_eight b; omega
  have hpow (n p : Nat) : PairLite.power n p = p ^ n := by
    unfold PairLite.power; split_ifs with h <;> simp [h]
  have hoff2 (x y z w : Nat) : offer2 b v R x y z w = offer2 b v R 0 0 z w := rfl
  have hoff3 (x y z w : Nat) : offer3 b v R x y z w = offer3 b v R 0 0 z w := rfl
  unfold PairLite.calcSum PairLite.totalCost
  simp only [total_eq_sum]
  -- Swap sums `(x, y, z, w)` -> `(z, w, x, y)` and restrict from `10` to `cap b + 2`
  have restrict (G : Nat → Nat → Nat → Nat → Int)
      (hzero : ∀ x < 10, ∀ y < 10, ∀ z < 10, ∀ w < 10,
        (FastRows.cap b + 1 < x ∨ FastRows.cap b + 1 < y ∨
         FastRows.cap b + 1 < z ∨ FastRows.cap b + 1 < w) → G x y z w = 0) :
      ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 10, ∑ w ∈ range 10, G x y z w =
      ∑ z ∈ range (FastRows.cap b + 2), ∑ w ∈ range (FastRows.cap b + 2),
      ∑ x ∈ range (FastRows.cap b + 2), ∑ y ∈ range (FastRows.cap b + 2), G x y z w := by
    have cut1 (f : Nat → Int) (hf : ∀ j < 10, FastRows.cap b + 1 < j → f j = 0) :
        ∑ j ∈ range 10, f j = ∑ j ∈ range (FastRows.cap b + 2), f j := by
      symm
      refine sum_subset (range_mono hcap) fun j hj hnot => ?_
      exact hf j (mem_range.mp hj) (by simp only [mem_range] at hnot; omega)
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
      refine sum_congr rfl fun z hz => ?_
      exact cut1 _ (fun w hw hgw =>
        hzero x (lt_of_lt_of_le (mem_range.mp hx) hcap) y (lt_of_lt_of_le (mem_range.mp hy) hcap) z (lt_of_lt_of_le (mem_range.mp hz) hcap) w hw (Or.inr (Or.inr (Or.inr hgw))))
    · rw [Finset.sum_comm]; conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext z; rw [Finset.sum_comm]; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
  rw [restrict _ (fun x hx y hy z hz w hw hgt => by simp [fastMass_eq_zero_of_gt b x y z w hx hy hz hw hgt])]
  simp only [mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hfm : FastEnd.fastMass b x y z w = 0
  · simp [hfm]
  · simp only [hfm, if_false, PairLite.calcOrient, PairLite.calcTerm, mask4, lanes, hpow,
      hoff2, hoff3, Nat.cast_mul]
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
        if inc || a || c || r then
          PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c r) (mask4 a c r o)
        else 0 := by
  -- Rewrite `channelEval` over `d : Mask` via `masksEquiv.symm : Masks.Mask ≃ Mask`
  have hsum (tag : Fin 3) :
      channelEval u b k (lanes e l) inc o tag R =
      ∑ a : Bool, ∑ c : Bool, ∑ r : Bool,
        lineItem (fromBits (mask4 inc a c r))
          (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) false (fromBits (mask4 a c r o)) R)
          (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) true (fromBits (mask4 a c r o)) R) tag := by
    unfold channelEval
    rw [← Equiv.sum_comp masksEquiv.symm]
    -- Parameterize `d : Fin 4 → Bool` by `(a, c, r, o')` with `pending (fromBits d) = o ↔ d 3 = o`
    have hpend (d : Masks.Mask) : pending (fromBits d) = d 3 := by
      simp [pending, fromBits, masksEquiv]
    have hneed (d : Masks.Mask) : needMask inc (fromBits d) = fromBits (mask4 inc (d 0) (d 1) (d 2)) := by
      ext j
      fin_cases j <;> simp [needMask, fromBits, masksEquiv, mask4]
    have hbi : (∑ d : Masks.Mask,
        if pending (fromBits d) = o then
          lineItem (needMask inc (fromBits d))
            (natCode u b k (lanes e l) (needMask inc (fromBits d)) false (fromBits d) R)
            (natCode u b k (lanes e l) (needMask inc (fromBits d)) true (fromBits d) R) tag
        else 0) =
      ∑ a : Bool, ∑ c : Bool, ∑ r : Bool, ∑ o' : Bool,
        if o' = o then
          lineItem (fromBits (mask4 inc a c r))
            (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) false (fromBits (mask4 a c r o')) R)
            (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) true (fromBits (mask4 a c r o')) R) tag
        else 0 := by
      let e4 : (Bool × Bool × Bool × Bool) ≃ Masks.Mask :=
        { toFun := fun ⟨a, c, r, o'⟩ => mask4 a c r o'
          invFun := fun d => (d 0, d 1, d 2, d 3)
          left_inv := fun ⟨a, c, r, o'⟩ => rfl
          right_inv := fun d => by funext j; fin_cases j <;> rfl }
      rw [← Equiv.sum_comp e4]
      simp only [Fintype.sum_prod_type, e4, hpend, hneed]
      refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun r _ =>
        sum_congr rfl fun o' _ => ?_
      have hm : mask4 a c r o' 0 = a ∧ mask4 a c r o' 1 = c ∧ mask4 a c r o' 2 = r ∧ mask4 a c r o' 3 = o' :=
        ⟨rfl, rfl, rfl, rfl⟩
      simp [hm]
    change (∑ d : Masks.Mask, _) = _
    rw [hbi]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
    simp [Finset.sum_ite_eq']
  have hcast (a c r : Bool) (tag : Fin 3) :
      (lineItem (fromBits (mask4 inc a c r))
        (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) false (fromBits (mask4 a c r o)) R)
        (natCode u b k (lanes e l) (fromBits (mask4 inc a c r)) true (fromBits (mask4 a c r o)) R) tag : Int) =
      if inc || a || c || r then
        if tag.val = 2 then PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c r) (mask4 a c r o) else 0
      else if tag.val = 0 then
        4 * PairLite.calcSum u b k (lanes e l) true R (mask4 inc a c r) (mask4 a c r o)
      else if tag.val = 1 then
        2 * (PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c r) (mask4 a c r o) -
             PairLite.calcSum u b k (lanes e l) true R (mask4 inc a c r) (mask4 a c r o))
      else 0 := by
    rw [simpleLineEq]
    unfold simpleLine
    have hthin := thinCode u b k (lanes e l) R (fromBits (mask4 inc a c r)) (fromBits (mask4 a c r o))
    have hm0 : mask4 inc a c r 0 = inc := rfl
    have hm1 : mask4 inc a c r 1 = a := rfl
    have hm2 : mask4 inc a c r 2 = c := rfl
    have hm3 : mask4 inc a c r 3 = r := rfl
    simp only [hm0, hm1, hm2, hm3]
    by_cases hne : (inc || a || c || r) = true
    · simp only [hne, if_true]
      fin_cases tag <;> simp [natCode_eq_calcSum]
    · simp only [hne, Bool.false_eq_true, if_false]
      fin_cases tag
      · simp [natCode_eq_calcSum]
      · simp [Nat.cast_sub hthin, natCode_eq_calcSum]
      · simp
  constructor
  · rw [hsum 0, Nat.cast_sum]
    simp_rw [Nat.cast_sum, hcast]
    cases inc <;> simp [Fintype.sum_bool]
  · rw [hsum 1, hsum 2, Nat.cast_sum, Nat.cast_sum]
    simp_rw [Nat.cast_sum, hcast]
    cases inc <;> simp [Fintype.sum_bool] <;> ring

/-! ### 4. Matching `BoxPoly29` inner/outer/combine steps to `PairLite.calcSum` -/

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
    let g := buildBlockGrid b
    ∀ oz ∈ buildOuterZW g u b v inc,
      oz.z ≤ FastRows.cap b + 1 ∧ oz.w ≤ FastRows.cap b + 1 ∧
      oz.sz = decide (oz.z ≤ FastRows.cap b) ∧ oz.sw = decide (oz.w ≤ FastRows.cap b) ∧
      (∀ R : Nat, oz.p2_0 + oz.p2_1 * (R : Int) = (offer2 b v R 0 0 oz.z oz.w : Int)) ∧
      (∀ R : Nat, oz.q3_0 + oz.q3_1 * (R : Int) = (offer3 b v R 0 0 oz.z oz.w : Int)) ∧
      (∀ R : Nat, oz.hi0 + oz.hi1 * (R : Int) =
        ((factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 oz.z oz.w) +
          factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 oz.z oz.w) : Nat) : Int)) := by
  intro g oz hoz
  unfold buildOuterZW at hoz
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hoz
  rcases hoz with ⟨z, hz, w, hw, hsome⟩
  split_ifs at hsome with hemp
  · cases hsome
  · injection hsome with hoz_eq
    subst hoz_eq
    have hcap_eq : g.cap = FastRows.cap b := rfl
    have hrad_eq : g.radix = FastRows.radix b := rfl
    have hz' : z ≤ FastRows.cap b + 1 := by omega
    have hw' : w ≤ FastRows.cap b + 1 := by omega
    have hnn := grid_cnt_eq b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) le_rfl le_rfl le_rfl le_rfl
    have hzn := grid_cnt_eq b (FastRows.cap b + 1) (FastRows.cap b + 1) z (FastRows.cap b + 1) le_rfl le_rfl hz' le_rfl
    have hnw := grid_cnt_eq b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) w le_rfl le_rfl le_rfl hw'
    refine ⟨hz', hw', rfl, rfl, ?_, ?_, ?_⟩
    · intro R
      simp only [offer2, hcap_eq, hrad_eq, hnn, hzn, hnw]
      split_ifs <;> push_cast <;> ring
    · intro R
      simp only [offer3, hcap_eq, hrad_eq, hnn, hnw]
      split_ifs <;> push_cast <;> ring
    · intro R
      simp only [factorAt, offer2, offer3, gridStarts_eq, hcap_eq, hrad_eq, hnn, hzn, hnw]
      split_ifs <;> push_cast <;> ring

private theorem computeInnerPair_eval (u b e : Nat) (v inc a_m1 c_m2 : Bool)
    (he : e ≤ 28) (oz : OuterZW) (hoz : oz ∈ buildOuterZW (buildBlockGrid b) u b v inc)
    (k : Nat) (hk : k ≤ 28 - e) (R : Nat) :
    let de := (if inc then 2 else 0) + (if a_m1 then 2 else 0)
    let pair := computeInnerPair oz (28 - e) (e - de) a_m1
    evalPoly (R : Int) ((if c_m2 then pair.1 else pair.2).getD k []) =
      innerSpec u b e k v inc a_m1 c_m2 R oz.z oz.w := by
  intro de pair
  obtain ⟨hz', hw', _, _, _, _, _⟩ := outerZW_spec u b v inc oz hoz
  -- Unpack `oz.pts` from `buildOuterZW`
  unfold buildOuterZW at hoz
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hoz
  rcases hoz with ⟨z, hz, w, hw, hsome⟩
  split_ifs at hsome with hemp
  · cases hsome
  injection hsome with hoz_eq
  -- Evaluate the foldl over `oz.pts` into 4 quadrant sums
  have hfold : ∀ (pts : List InnerPt) (a00 a01 a10 a11 : PolyVec),
      let res := pts.foldl (fun (q00, q01, q10, q11) pt =>
        let ra := if a_m1 then pt.raT else pt.raF
        if ra.isEmpty then (q00, q01, q10, q11)
        else
          let bp := mulLinPow pt.lo0 pt.lo1 (e - de) ra
          let rows := stepK pt.ctr0 pt.ctr1 (28 - e + 1) bp
          if pt.sx then
            if pt.sy then (q00, q01, q10, addVec q11 rows)
            else (q00, q01, addVec q10 rows, q11)
          else
            if pt.sy then (q00, addVec q01 rows, q10, q11)
            else (addVec q00 rows, q01, q10, q11)) (a00, a01, a10, a11)
      (evalPoly (R : Int) (res.1.getD k []) = evalPoly (R : Int) (a00.getD k []) +
        (pts.map fun pt => if !pt.sx && !pt.sy then
          evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum) ∧
      (evalPoly (R : Int) (res.2.1.getD k []) = evalPoly (R : Int) (a01.getD k []) +
        (pts.map fun pt => if !pt.sx && pt.sy then
          evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum) ∧
      (evalPoly (R : Int) (res.2.2.1.getD k []) = evalPoly (R : Int) (a10.getD k []) +
        (pts.map fun pt => if pt.sx && !pt.sy then
          evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum) ∧
      (evalPoly (R : Int) (res.2.2.2.getD k []) = evalPoly (R : Int) (a11.getD k []) +
        (pts.map fun pt => if pt.sx && pt.sy then
          evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum) := by
    intro pts
    induction pts with
    | nil => intro a00 a01 a10 a11; simp
    | cons pt pts ih =>
      intro a00 a01 a10 a11
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hra : (if a_m1 then pt.raT else pt.raF).isEmpty = true
      · have hemp_ra : (if a_m1 then pt.raT else pt.raF) = [] := List.isEmpty_iff.mp hra
        simp only [hra, if_true, hemp_ra, evalPoly, zero_mul, ite_self, zero_add]
        exact ih a00 a01 a10 a11
      · simp only [hra, Bool.false_eq_true, if_false]
        have hrow := getD_stepK pt.ctr0 pt.ctr1 (28 - e + 1)
          (mulLinPow pt.lo0 pt.lo1 (e - de) (if a_m1 then pt.raT else pt.raF)) k R (by omega)
        rw [evalPoly_mulLinPow] at hrow
        cases hsx : pt.sx <;> cases hsy : pt.sy <;>
          simp only [if_true, if_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
            Bool.false_and, zero_add]
        · obtain ⟨h00, h01, h10, h11⟩ := ih (addVec a00 _) a01 a10 a11
          refine ⟨?_, h01, h10, h11⟩
          rw [h00, getD_addVec, hrow]; ring
        · obtain ⟨h00, h01, h10, h11⟩ := ih a00 (addVec a01 _) a10 a11
          refine ⟨h00, ?_, h10, h11⟩
          rw [h01, getD_addVec, hrow]; ring
        · obtain ⟨h00, h01, h10, h11⟩ := ih a00 a01 (addVec a10 _) a11
          refine ⟨h00, h01, ?_, h11⟩
          rw [h10, getD_addVec, hrow]; ring
        · obtain ⟨h00, h01, h10, h11⟩ := ih a00 a01 a10 (addVec a11 _)
          refine ⟨h00, h01, h10, ?_⟩
          rw [h11, getD_addVec, hrow]; ring
  obtain ⟨h00, h01, h10, h11⟩ := hfold oz.pts [] [] [] []
  simp only [evalPoly, zero_add] at h00 h01 h10 h11
  -- Combine quadrants according to `(a_m1, c_m2)`
  have hcomb :
      evalPoly (R : Int) ((if c_m2 then pair.1 else pair.2).getD k []) =
      (oz.pts.map fun pt =>
        signAxis a_m1 pt.sx * signAxis c_m2 pt.sy *
        (evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) *
          (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k)).sum := by
    have hlin (f00 f01 f10 f11 : Int) :
        f00 * (oz.pts.map fun pt => if !pt.sx && !pt.sy then
          evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum +
        f01 * (oz.pts.map fun pt => if !pt.sx && pt.sy then
          evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum +
        f10 * (oz.pts.map fun pt => if pt.sx && !pt.sy then
          evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum +
        f11 * (oz.pts.map fun pt => if pt.sx && pt.sy then
          evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k else 0).sum =
        (oz.pts.map fun pt =>
          (if pt.sx then (if pt.sy then f11 else f10) else (if pt.sy then f01 else f00)) *
          (evalPoly (R : Int) (if a_m1 then pt.raT else pt.raF) * (pt.lo0 + pt.lo1 * R) ^ (e - de) * (pt.ctr0 + pt.ctr1 * R) ^ k)).sum := by
      induction oz.pts with
      | nil => simp
      | cons pt pts ih =>
        simp only [List.map_cons, List.sum_cons]
        cases pt.sx <;> cases pt.sy <;> simp only [if_true, if_false, Bool.not_true, Bool.not_false,
          Bool.and_true, Bool.and_false, Bool.false_and, zero_add] <;> linarith
    cases c_m2 <;> cases a_m1
    · simp only [pair, computeInnerPair, if_false, getD_subVec, h00, h01, h10, h11]
      have h1 := hlin 1 (-1) (-1) 1
      have h2 : ∀ pt : InnerPt,
          (if pt.sx then (if pt.sy then (1 : Int) else -1) else (if pt.sy then -1 else 1)) =
          signAxis false pt.sx * signAxis false pt.sy := by
        intro pt; cases pt.sx <;> cases pt.sy <;> rfl
      simp_rw [h2] at h1
      linarith
    · simp only [pair, computeInnerPair, if_true, if_false, getD_subVec, h10, h11]
      have h1 := hlin 0 0 1 (-1)
      have h2 : ∀ pt : InnerPt,
          (if pt.sx then (if pt.sy then (-1 : Int) else 1) else (if pt.sy then 0 else 0)) =
          signAxis true pt.sx * signAxis false pt.sy := by
        intro pt; cases pt.sx <;> cases pt.sy <;> rfl
      simp_rw [h2] at h1
      linarith
    · simp only [pair, computeInnerPair, if_true, if_false, getD_subVec, h01, h11]
      have h1 := hlin 0 1 0 (-1)
      have h2 : ∀ pt : InnerPt,
          (if pt.sx then (if pt.sy then (-1 : Int) else 0) else (if pt.sy then 1 else 0)) =
          signAxis false pt.sx * signAxis true pt.sy := by
        intro pt; cases pt.sx <;> cases pt.sy <;> rfl
      simp_rw [h2] at h1
      linarith
    · simp only [pair, computeInnerPair, if_true, h11]
      have h1 := hlin 0 0 0 1
      have h2 : ∀ pt : InnerPt,
          (if pt.sx then (if pt.sy then (1 : Int) else 0) else (if pt.sy then 0 else 0)) =
          signAxis true pt.sx * signAxis true pt.sy := by
        intro pt; cases pt.sx <;> cases pt.sy <;> rfl
      simp_rw [h2] at h1
      linarith
  rw [hcomb, ← hoz_eq]
  -- Expand `oz.pts` sum over `x, y ∈ range (cap b + 2)` and substitute `grid_cnt_eq` / `grid_mass_eq`
  have hmap_sum (n : Nat) (F : Nat → Option InnerPt) (G : InnerPt → Int) :
      ((List.range n).filterMap F |>.map G).sum =
      ∑ j ∈ range n, match F j with | none => 0 | some pt => G pt := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih, sum_range_succ]
      cases hF : F n <;> simp
  have hflat_sum (n : Nat) (F : Nat → List InnerPt) (G : InnerPt → Int) :
      ((List.range n).flatMap F |>.map G).sum =
      ∑ j ∈ range n, ((F j).map G).sum := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, sum_range_succ]
      simp
  rw [hflat_sum]
  unfold innerSpec
  refine sum_congr rfl fun x hx => ?_
  rw [hmap_sum]
  refine sum_congr rfl fun y hy => ?_
  have hx' : x ≤ FastRows.cap b + 1 := Nat.le_of_lt_succ (mem_range.mp hx)
  have hy' : y ≤ FastRows.cap b + 1 := Nat.le_of_lt_succ (mem_range.mp hy)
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
    have hp0 :
        ((if FastRows.cap b + 1 ≤ x then 16 * (FastRows.radix b : Int) else 0) +
         (if v then 0 else 32 * (FastRows.cnt b x (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int)) +
         (if FastRows.cap b + 1 ≤ y then 8 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ z then 4 * (FastRows.cnt b (FastRows.cap b + 1) y (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ w then 2 * (FastRows.cnt b (FastRows.cap b + 1) y z (FastRows.cap b + 1) : Int) else 0)) +
        (2 * (FastRows.cnt b (FastRows.cap b + 1) y z w : Int)) * (R : Int) =
        (offer0 b v R x y z w : Int) := by
      simp only [offer0]; split_ifs <;> push_cast <;> ring
    have hq1 :
        ((if FastRows.cap b + 1 ≤ y then 16 * (FastRows.radix b : Int) else 0) +
         (if v then 0 else 32 * (FastRows.cnt b (FastRows.cap b + 1) y (FastRows.cap b + 1) (FastRows.cap b + 1) : Int)) +
         (if FastRows.cap b + 1 ≤ z then 8 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ w then 4 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) z (FastRows.cap b + 1) : Int) else 0)) +
        (4 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) z w : Int)) * (R : Int) =
        (offer1 b v R x y z w : Int) := by
      simp only [offer1]; split_ifs <;> push_cast <;> ring
    have hctr :
        ((if FastRows.cap b + 1 ≤ x then 8 * (FastRows.cnt b (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ y then 4 * (FastRows.cnt b x (FastRows.cap b + 1) (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ z then 2 * (FastRows.cnt b x y (FastRows.cap b + 1) (FastRows.cap b + 1) : Int) else 0) +
         (if FastRows.cap b + 1 ≤ w then (FastRows.cnt b x y z (FastRows.cap b + 1) : Int) else 0)) +
        (FastRows.cnt b x y z w : Int) * (R : Int) =
        (center b R x y z w : Int) := by
      simp only [center]; split_ifs <;> push_cast <;> ring
    have hlo :
        ((if 0 < starts u b then (0 : Int) else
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
          resOp true (decide (1 < gridStarts u b)) (gridRadix b) _ _
            (resOp inc (decide (0 < gridStarts u b)) (gridRadix b) _ _ [(FastEnd.fastMass b x y z w : Int)])
        else
          resOp false (decide (1 < gridStarts u b)) (gridRadix b) _ _
            (resOp inc (decide (0 < gridStarts u b)) (gridRadix b) _ _ [(FastEnd.fastMass b x y z w : Int)])) =
        (FastEnd.fastMass b x y z w : Int) *
          (reserve inc (decide (0 < starts u b)) b (offer0 b v R x y z w) : Int) *
          (reserve a_m1 (decide (1 < starts u b)) b (offer1 b v R x y z w) : Int) := by
      cases a_m1 <;>
        simp only [if_true, if_false, gridStarts_eq] <;>
        rw [evalPoly_resOp R _ _ b _ _ _ _ hq1, evalPoly_resOp R _ _ b _ _ _ _ hp0] <;>
        simp [evalPoly]
    simp only [hnn, hxn, hyn, hyz, hyzw, hnz, hnzw, hxy, hxyz, hxyzw, gridStarts_eq]
    rw [hra_eq, hlo, hctr]
    push_cast
    ring

/-! ### 5. Invariant for `stepItems`, `reduceZW`, `evalUhSlice`, `combineAtL`, and `loopLStep` -/

private def gatherNoFall (u b e uh k : Nat) (v inc a_m1 c_m2 r_m3 o : Bool) (R : Nat) : Int :=
  let s := starts u b
  ∑ z ∈ range (FastRows.cap b + 2), ∑ w ∈ range (FastRows.cap b + 2),
    signAxis r_m3 (decide (z ≤ FastRows.cap b)) * signAxis o (decide (w ≤ FastRows.cap b)) *
    ((reserve c_m2 (decide (2 < s)) b (offer2 b v R 0 0 z w) *
      reserve r_m3 (decide (3 < s)) b (offer3 b v R 0 0 z w) *
      (factorAt (decide (2 < s)) (offer2 b v R 0 0 z w) +
       factorAt (decide (3 < s)) (offer3 b v R 0 0 z w)) ^ uh : Nat) : Int) *
    innerSpec u b e k v inc a_m1 c_m2 R z w

private def itemsMatch (u b e uh : Nat) (v inc a_m1 c_m2 : Bool)
    (items : List (OuterZW × PolyVec)) : Prop :=
  items.map Prod.fst = buildOuterZW (buildBlockGrid b) u b v inc ∧
  ∀ item ∈ items, ∀ k ≤ 28 - e - uh, ∀ R : Nat,
    evalPoly (R : Int) (item.2.getD k []) =
      innerSpec u b e k v inc a_m1 c_m2 R item.1.z item.1.w *
      (((factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 item.1.z item.1.w) +
         factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 item.1.z item.1.w)) ^ uh : Nat) : Int)

private theorem stepItems_preserves {u b e uh : Nat} {v inc a_m1 c_m2 : Bool}
    {items : List (OuterZW × PolyVec)} (h : itemsMatch u b e uh v inc a_m1 c_m2 items) :
    itemsMatch u b e (uh + 1) v inc a_m1 c_m2 (stepItems (28 - e - (uh + 1)) items) := by
  refine ⟨?_, ?_⟩
  · simp [stepItems, List.map_map, Function.comp, h.1]
  · intro item hitem k hk R
    simp only [stepItems, List.mem_map] at hitem
    rcases hitem with ⟨⟨oz, vec⟩, hmem, rfl⟩
    have hoz : oz ∈ buildOuterZW (buildBlockGrid b) u b v inc := by
      rw [← h.1]; exact List.mem_map.mpr ⟨(oz, vec), hmem, rfl⟩
    obtain ⟨_, _, _, _, _, _, hhi⟩ := outerZW_spec u b v inc oz hoz
    rw [getD_mulLinVec, getD_take_eq _ _ _ _ (by omega), h.2 (oz, vec) hmem k (by omega) R, hhi R]
    push_cast
    ring

private theorem reduceZW_eval {u b e uh max_k : Nat} {v inc a_m1 c_m2 r_m3 : Bool}
    {items : List (OuterZW × PolyVec)} (h : itemsMatch u b e uh v inc a_m1 c_m2 items)
    (hmk : max_k ≤ 28 - e - uh) (k : Nat) (hk : k ≤ max_k) (o : Bool) (R : Nat) :
    let res := reduceZW (gridRadix b) (gridStarts u b) max_k c_m2 r_m3 items
    evalPoly (R : Int) ((if o then res.1 else res.2).getD k []) =
      gatherNoFall u b e uh k v inc a_m1 c_m2 r_m3 o R := by
  intro res
  -- Evaluate the foldl over `items`
  have hfold : ∀ (ls : List (OuterZW × PolyVec)) (aT aF : PolyVec),
      (∀ item ∈ ls, item ∈ items) →
      let r := ls.foldl (fun (aT, aF) (oz, vec) =>
        if r_m3 && !oz.sz then (aT, aF)
        else
          let v0 := vec.take (max_k + 1)
          let v1 := resOpVec c_m2 (decide (2 < gridStarts u b)) (gridRadix b) oz.p2_0 oz.p2_1 v0
          let v2 := resOpVec r_m3 (decide (3 < gridStarts u b)) (gridRadix b) oz.q3_0 oz.q3_1 v1
          let neg := !r_m3 && oz.sz
          if oz.sw then
            (if neg then subVec aT v2 else addVec aT v2, aF)
          else
            (aT, if neg then subVec aF v2 else addVec aF v2)) (aT, aF)
      evalPoly (R : Int) (r.1.getD k []) = evalPoly (R : Int) (aT.getD k []) +
        (ls.map fun (oz, _) =>
          if oz.sw then
            signAxis r_m3 oz.sz *
            ((reserve c_m2 (decide (2 < starts u b)) b (offer2 b v R 0 0 oz.z oz.w) *
              reserve r_m3 (decide (3 < starts u b)) b (offer3 b v R 0 0 oz.z oz.w) *
              (factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 oz.z oz.w) +
               factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 oz.z oz.w)) ^ uh : Nat) : Int) *
            innerSpec u b e k v inc a_m1 c_m2 R oz.z oz.w
          else 0).sum ∧
      evalPoly (R : Int) (r.2.getD k []) = evalPoly (R : Int) (aF.getD k []) +
        (ls.map fun (oz, _) =>
          if !oz.sw then
            signAxis r_m3 oz.sz *
            ((reserve c_m2 (decide (2 < starts u b)) b (offer2 b v R 0 0 oz.z oz.w) *
              reserve r_m3 (decide (3 < starts u b)) b (offer3 b v R 0 0 oz.z oz.w) *
              (factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 oz.z oz.w) +
               factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 oz.z oz.w)) ^ uh : Nat) : Int) *
            innerSpec u b e k v inc a_m1 c_m2 R oz.z oz.w
          else 0).sum := by
    intro ls
    induction ls with
    | nil => intro aT aF _; simp
    | cons item ls ih =>
      intro aT aF hsub
      rcases item with ⟨oz, vec⟩
      have hmem : (oz, vec) ∈ items := hsub _ (List.mem_cons_self _ _)
      have hoz : oz ∈ buildOuterZW (buildBlockGrid b) u b v inc := by
        rw [← h.1]; exact List.mem_map.mpr ⟨(oz, vec), hmem, rfl⟩
      obtain ⟨_, _, _, _, hp2, hq3, _⟩ := outerZW_spec u b v inc oz hoz
      have hsub' : ∀ x ∈ ls, x ∈ items := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hv2 : evalPoly (R : Int)
          ((resOpVec r_m3 (decide (3 < gridStarts u b)) (gridRadix b) oz.q3_0 oz.q3_1
            (resOpVec c_m2 (decide (2 < gridStarts u b)) (gridRadix b) oz.p2_0 oz.p2_1
              (vec.take (max_k + 1)))).getD k []) =
          ((reserve c_m2 (decide (2 < starts u b)) b (offer2 b v R 0 0 oz.z oz.w) *
            reserve r_m3 (decide (3 < starts u b)) b (offer3 b v R 0 0 oz.z oz.w) *
            (factorAt (decide (2 < starts u b)) (offer2 b v R 0 0 oz.z oz.w) +
             factorAt (decide (3 < starts u b)) (offer3 b v R 0 0 oz.z oz.w)) ^ uh : Nat) : Int) *
          innerSpec u b e k v inc a_m1 c_m2 R oz.z oz.w := by
        rw [evalPoly_resOpVec R r_m3 _ b _ _ _ _ k (hq3 R),
            evalPoly_resOpVec R c_m2 _ b _ _ _ _ k (hp2 R),
            getD_take_eq _ _ _ _ (by omega),
            h.2 (oz, vec) hmem k (by omega) R]
        push_cast; ring
      cases hrm : r_m3 <;> cases hsz : oz.sz <;> cases hsw : oz.sw <;>
        simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and,
          Bool.false_and, if_true, if_false, signAxis, zero_mul, one_mul, neg_one_mul, zero_add]
      all_goals
        first
        | (obtain ⟨h1, h2⟩ := ih aT aF hsub'; exact ⟨h1, h2⟩)
        | (obtain ⟨h1, h2⟩ := ih (addVec aT _) aF hsub'; refine ⟨?_, h2⟩; rw [h1, getD_addVec, hv2]; ring)
        | (obtain ⟨h1, h2⟩ := ih (subVec aT _) aF hsub'; refine ⟨?_, h2⟩; rw [h1, getD_subVec, hv2]; ring)
        | (obtain ⟨h1, h2⟩ := ih aT (addVec aF _) hsub'; refine ⟨h1, ?_⟩; rw [h2, getD_addVec, hv2]; ring)
        | (obtain ⟨h1, h2⟩ := ih aT (subVec aF _) hsub'; refine ⟨h1, ?_⟩; rw [h2, getD_subVec, hv2]; ring)
  obtain ⟨hT, hF⟩ := hfold items [] [] (fun _ hx => hx)
  simp only [evalPoly, zero_add] at hT hF
  -- Combine `o = true` (`aT`) and `o = false` (`aF - aT`) and rewrite `items.map Prod.fst = buildOuterZW ...`
  have hmap_oz : ∀ (G : OuterZW → Int),
      (items.map fun (oz, _) => G oz).sum =
      ((buildOuterZW (buildBlockGrid b) u b v inc).map G).sum := by
    intro G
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
    · simp only [res, reduceZW, if_false, getD_subVec, hF, hT]
      rw [hmap_oz, hmap_oz]
      clear hF hT hfold
      induction buildOuterZW (buildBlockGrid b) u b v inc with
      | nil => simp
      | cons oz ozs ih =>
        simp only [List.map_cons, List.sum_cons]
        cases oz.sw <;> simp [signAxis] <;> linarith
    · simp only [res, reduceZW, if_true, hT]
      rw [hmap_oz]
      congr 1; apply List.map_congr_left; intro oz _
      cases oz.sw <;> simp [signAxis]
  rw [hcomb]
  -- Expand `buildOuterZW` over `z, w ∈ range (cap b + 2)`; empty `pts` implies `innerSpec = 0`
  unfold buildOuterZW gatherNoFall
  have hflat (n : Nat) (F : Nat → List OuterZW) (G : OuterZW → Int) :
      ((List.range n).flatMap F |>.map G).sum = ∑ j ∈ range n, ((F j).map G).sum := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  have hfmap (n : Nat) (F : Nat → Option OuterZW) (G : OuterZW → Int) :
      ((List.range n).filterMap F |>.map G).sum =
      ∑ j ∈ range n, match F j with | none => 0 | some oz => G oz := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih, sum_range_succ]
      cases hF : F n <;> simp
  rw [hflat]
  refine sum_congr rfl fun z hz => ?_
  rw [hfmap]
  refine sum_congr rfl fun w hw => ?_
  split_ifs with hemp
  · simp only [mul_zero]
    -- `pts` is empty => every `x, y ≤ cap b + 1` has `fastMass b x y z w = 0` => `innerSpec = 0`
    symm
    refine mul_eq_zero_of_right _ (sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_)
    have hz' : z ≤ FastRows.cap b + 1 := Nat.le_of_lt_succ (mem_range.mp hz)
    have hw' : w ≤ FastRows.cap b + 1 := Nat.le_of_lt_succ (mem_range.mp hw)
    have hx' : x ≤ FastRows.cap b + 1 := Nat.le_of_lt_succ (mem_range.mp hx)
    have hy' : y ≤ FastRows.cap b + 1 := Nat.le_of_lt_succ (mem_range.mp hy)
    have hfm0 : FastEnd.fastMass b x y z w = 0 := by
      by_contra hne
      have hm := grid_mass_eq b x y z w hx' hy' hz' hw'
      have hnil := List.isEmpty_iff.mp hemp
      have hmem : ∀ a ∈ (List.range (FastRows.cap b + 2)).flatMap (fun x =>
          (List.range (FastRows.cap b + 2)).filterMap (fun y =>
            if (buildBlockGrid b).getMass x y z w == 0 then none else some ())), False := by
        rw [List.eq_nil_iff_forall_not_mem] at hnil
        intro a ha
        simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at ha
        rcases ha with ⟨x0, hx0, y0, hy0, h0⟩
        split_ifs at h0 with hm0
        · cases h0
        · exact hnil _ (List.mem_flatMap.mpr ⟨x0, List.mem_range.mpr hx0,
            List.mem_filterMap.mpr ⟨y0, List.mem_range.mpr hy0, by simp [hm0]⟩⟩)
      exact hmem () (List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (mem_range.mp hx),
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
    de ≤ e → uh + dl ≤ 28 - e →
    ∀ k ≤ 28 - e - (uh + dl), ∀ o R,
      evalPoly (R : Int) ((if o then (sl.vF a_m1 c_m2 r_m3).1 else (sl.vF a_m1 c_m2 r_m3).2).getD k []) =
        gatherNoFall u b e uh k false inc a_m1 c_m2 r_m3 o R)

private theorem evalUhSlice_spec {u b e uh : Nat} {inc : Bool}
    {cT : List (OuterZW × PolyVec)}
    {cF : Bool → Bool → List (OuterZW × PolyVec)}
    (hT : ¬inc → itemsMatch u b e uh true false false false cT)
    (hF : ∀ a_m1 c_m2 : Bool,
      ((if inc then 2 else 0) + (if a_m1 then 2 else 0)) ≤ e →
      ¬(a_m1 ∧ 1 < starts u b) →
      itemsMatch u b e uh false inc a_m1 c_m2 (cF a_m1 c_m2)) :
    uhSliceSpec u b e uh inc (evalUhSlice (gridRadix b) (gridStarts u b) e uh inc cT cF) := by
  constructor
  · intro hni k hk o R
    have hni' : inc = false := Bool.eq_false_iff.mpr hni
    subst hni'
    simpa [evalUhSlice] using reduceZW_eval (hT hni) le_rfl k hk o R
  · intro a_m1 c_m2 r_m3 de dl hde hdl k hk o R
    -- Handle zero cases (`a_m1 ∧ 1 < s`, `c_m2 ∧ 2 < s`, `r_m3 ∧ 3 < s`) vs active case
    have hres : ∀ (a c rm : Bool),
        (evalUhSlice (gridRadix b) (gridStarts u b) e uh inc cT cF).vF a c rm =
        let de' := (if inc then 2 else 0) + (if a then 2 else 0)
        let dl' := (if c then 2 else 0) + (if rm then 2 else 0)
        if de' > e || (a && 1 < gridStarts u b) || (c && 2 < gridStarts u b) || (rm && 3 < gridStarts u b) || uh + dl' > 28 - e then
          ([], [])
        else reduceZW (gridRadix b) (gridStarts u b) (28 - e - (uh + dl')) c rm (cF a c) := by
      intro a c rm; cases a <;> cases c <;> cases rm <;> rfl
    rw [hres]
    by_cases ha : a_m1 = true ∧ 1 < starts u b
    · have hc : (decide (de > e) || (a_m1 && decide (1 < gridStarts u b)) || (c_m2 && decide (2 < gridStarts u b)) ||
          (r_m3 && decide (3 < gridStarts u b)) || decide (uh + dl > 28 - e)) = true := by
        simp [ha.1, ha.2, gridStarts_eq]
      simp only [de, dl, hc, if_true, ite_self, evalPoly]
      symm
      refine sum_eq_zero fun z _ => sum_eq_zero fun w _ => mul_eq_zero_of_right _
        (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_)
      simp [ha.1, ha.2, PairLite.reserve]
    · by_cases hcm : c_m2 = true ∧ 2 < starts u b
      · have hc : (decide (de > e) || (a_m1 && decide (1 < gridStarts u b)) || (c_m2 && decide (2 < gridStarts u b)) ||
            (r_m3 && decide (3 < gridStarts u b)) || decide (uh + dl > 28 - e)) = true := by
          simp [hcm.1, hcm.2, gridStarts_eq]
        simp only [de, dl, hc, if_true, ite_self, evalPoly]
        symm
        refine sum_eq_zero fun z _ => sum_eq_zero fun w _ => ?_
        simp [hcm.1, hcm.2, PairLite.reserve]
      · by_cases hrm : r_m3 = true ∧ 3 < starts u b
        · have hc : (decide (de > e) || (a_m1 && decide (1 < gridStarts u b)) || (c_m2 && decide (2 < gridStarts u b)) ||
              (r_m3 && decide (3 < gridStarts u b)) || decide (uh + dl > 28 - e)) = true := by
            simp [hrm.1, hrm.2, gridStarts_eq]
          simp only [de, dl, hc, if_true, ite_self, evalPoly]
          symm
          refine sum_eq_zero fun z _ => sum_eq_zero fun w _ => ?_
          simp [hrm.1, hrm.2, PairLite.reserve]
        · have hc : (decide (de > e) || (a_m1 && decide (1 < gridStarts u b)) || (c_m2 && decide (2 < gridStarts u b)) ||
              (r_m3 && decide (3 < gridStarts u b)) || decide (uh + dl > 28 - e)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, not_lt,
              gridStarts_eq]
            refine ⟨⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, by omega⟩
            · cases a_m1 <;> simp_all
            · cases c_m2 <;> simp_all
            · cases r_m3 <;> simp_all
          simp only [de, dl, hc, Bool.false_eq_true, if_false]
          exact reduceZW_eval (hF a_m1 c_m2 hde ha) (by omega) k hk o R

private theorem combineAtL_eval {u b e l : Nat} {inc : Bool} {s0 s2 s4 : UhSlice}
    (hel : e + l ≤ 28)
    (hs0 : uhSliceSpec u b e l inc s0)
    (hs2 : 2 ≤ l → uhSliceSpec u b e (l - 2) inc s2)
    (hs4 : 4 ≤ l → uhSliceSpec u b e (l - 4) inc s4)
    (k : Nat) (hk : k ≤ 28 - (e + l)) (o : Bool) (R : Nat) :
    let res := combineAtL e l inc s0 s2 s4
    let pair := if o then res.2 else res.1
    evalPoly (R : Int) (pair.1.getD k []) = (channelEval u b k (lanes e l) inc o 0 R : Int) ∧
    evalPoly (R : Int) (pair.2.getD k []) =
      (channelEval u b k (lanes e l) inc o 1 R : Int) +
      (channelEval u b k (lanes e l) inc o 2 R : Int) := by
  intro res pair
  obtain ⟨hev, hod⟩ := channelEval_expand u b k e l inc o R
  have hterm (v a c rm : Bool) :
      PairLite.calcSum u b k (lanes e l) v R (mask4 inc a c rm) (mask4 a c rm o) =
        let de := (if inc then 2 else 0) + (if a then 2 else 0)
        let dl := (if c then 2 else 0) + (if rm then 2 else 0)
        ((fallNat e de * fallNat l dl : Nat) : Int) * gatherNoFall u b e (l - dl) k v inc a c rm o R := by
    rw [pairLite_calcSum_expand]
    have hrcF : roleCount (mask4 inc a c rm) false = (if inc then 2 else 0) + (if a then 2 else 0) := by
      unfold roleCount mask4; rfl
    have hrcT : roleCount (mask4 inc a c rm) true = (if c then 2 else 0) + (if rm then 2 else 0) := by
      unfold roleCount mask4; rfl
    simp only [hrcF, hrcT, fallNat_eq, gatherNoFall, innerSpec, mul_comm (fall l _) (fall e _)]
  have hfall_zero (n m : Nat) (h : n < m) : fallNat n m = 0 := by
    rw [fallNat_eq, fallLite]; exact Nat.descFactorial_eq_zero_iff_lt.mpr h
  have hpick_term (a c rm : Bool) (hne : (inc || a || c || rm) = true) :
      let de := (if inc then 2 else 0) + (if a then 2 else 0)
      let dl := (if c then 2 else 0) + (if rm then 2 else 0)
      (if de > e || dl > l then (0 : Int)
       else
         let fe := (if de == 0 then (fallNat e 0 : Int) else if de == 2 then (fallNat e 2 : Int) else (fallNat e 4 : Int))
         let fl := (if dl == 0 then (fallNat l 0 : Int) else if dl == 2 then (fallNat l 2 : Int) else (fallNat l 4 : Int))
         let sl := if dl == 0 then s0 else if dl == 2 then s2 else s4
         fe * fl * evalPoly (R : Int) ((if o then (sl.vF a c rm).1 else (sl.vF a c rm).2).getD k [])) =
      PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c rm) (mask4 a c rm o) := by
    intro de dl
    rw [hterm]
    by_cases hgt : de > e ∨ dl > l
    · have hcond : (decide (de > e) || decide (dl > l)) = true := by
        rcases hgt with h | h <;> simp [h]
      simp only [hcond, if_true]
      rcases hgt with h | h
      · simp [hfall_zero e de h]
      · simp [hfall_zero l dl h]
    · push_neg at hgt
      have hcond : (decide (de > e) || decide (dl > l)) = false := by simp [hgt.1, hgt.2]
      simp only [hcond, Bool.false_eq_true, if_false]
      have hde_cases : de = 0 ∨ de = 2 ∨ de = 4 := by
        unfold de; cases inc <;> cases a <;> simp
      have hdl_cases : dl = 0 ∨ dl = 2 ∨ dl = 4 := by
        unfold dl; cases c <;> cases rm <;> simp
      have hfe : (if de == 0 then (fallNat e 0 : Int) else if de == 2 then (fallNat e 2 : Int) else (fallNat e 4 : Int)) =
          (fallNat e de : Int) := by rcases hde_cases with h | h | h <;> simp [h]
      have hfl : (if dl == 0 then (fallNat l 0 : Int) else if dl == 2 then (fallNat l 2 : Int) else (fallNat l 4 : Int)) =
          (fallNat l dl : Int) := by rcases hdl_cases with h | h | h <;> simp [h]
      rw [hfe, hfl]
      rcases hdl_cases with hdl0 | hdl2 | hdl4
      · simp only [hdl0, beq_self_eq_true, if_true, Nat.sub_zero]
        rw [hs0.2 a c rm hgt.1 (by omega) k (by omega) o R]; push_cast; ring
      · simp only [hdl2, beq_self_eq_true, if_true, if_false]
        rw [(hs2 (by omega)).2 a c rm hgt.1 (by omega) k (by omega) o R]; push_cast; ring
      · simp only [hdl4, beq_self_eq_true, if_true, if_false]
        rw [(hs4 (by omega)).2 a c rm hgt.1 (by omega) k (by omega) o R]; push_cast; ring
  constructor
  · rw [hev]
    cases inc
    · have h0 := hs0.1 (by decide) k (by omega) o R
      have ht := hterm true false false false
      cases o <;> simp only [pair, res, combineAtL, if_true, if_false, getD_scaleVec, h0, ht,
        fallNat, Nat.cast_one, mul_one, Nat.sub_zero] <;> ring
    · cases o <;> simp [pair, res, combineAtL, evalPoly]
  · rw [hod]
    have hexpand : ∀ o' : Bool,
        evalPoly (R : Int) ((if o' then (combineAtL e l inc s0 s2 s4).2.2 else (combineAtL e l inc s0 s2 s4).1.2).getD k []) =
        (if inc then 0
         else 2 * (evalPoly (R : Int) ((if o' then (s0.vF false false false).1 else (s0.vF false false false).2).getD k []) -
                   evalPoly (R : Int) ((if o' then s0.vT_000.1 else s0.vT_000.2).getD k []))) +
        ∑ a : Bool, ∑ c : Bool, ∑ rm : Bool,
          if inc || a || c || rm then
            PairLite.calcSum u b k (lanes e l) false R (mask4 inc a c rm) (mask4 a c rm o')
          else 0 := by
      intro o'
      cases o' <;>
        simp only [combineAtL, if_true, if_false, getD_addVec, getD_scaleVec, getD_subVec, evalPoly,
          Fintype.sum_bool, fallNat, Nat.cast_one, mul_one] <;>
        cases inc <;>
        simp only [Bool.false_or, Bool.true_or, Bool.not_true, Bool.not_false, if_true, if_false,
          evalPoly, getD_addVec, getD_scaleVec, zero_add, add_zero] <;>
        simp_rw [← hpick_term] <;>
        ring
    rw [hexpand o]
    cases inc
    · have hT0 := hs0.1 (by decide) k (by omega) o R
      have hF0 := hs0.2 false false false (by decide) (by omega) k (by omega) o R
      have htT := hterm true false false false
      have htF := hterm false false false false
      simp only [if_false, hT0, hF0, htT, htF, fallNat, Nat.cast_one, mul_one, Nat.sub_zero]
      ring
    · simp

theorem combineAtL_coeff_eq {u b e l : Nat} {inc : Bool} {s0 s2 s4 : UhSlice}
    (hel : e + l ≤ 28)
    (hs0 : uhSliceSpec u b e l inc s0)
    (hs2 : 2 ≤ l → uhSliceSpec u b e (l - 2) inc s2)
    (hs4 : 4 ≤ l → uhSliceSpec u b e (l - 4) inc s4)
    (k : Nat) (hk : k + e + l ≤ 28) (o : Bool) (s : Nat) (hs : s ≤ k + e + l) :
    let res := combineAtL e l inc s0 s2 s4
    let pair := if o then res.2 else res.1
    (pair.1.getD k []).getD s 0 = (K u b k e l inc o 0 s : Int) ∧
    (pair.2.getD k []).getD s 0 = (K u b k e l inc o 1 s + K u b k e l inc o 2 s : Int) := by
  intro res pair
  have hlen : populationSize k (lanes e l) = k + e + l := by
    simp [populationSize, lanes]; omega
  have hK (tag : Fin 3) (j : Nat) (hj : j ≤ k + e + l) :
      channel u b k (lanes e l) inc o j tag = K u b k e l inc o tag.val j := by
    rw [← Direct.rate_eq tag hk hj, Direct.rate_fetch tag hk hj,
      fetchEq u b e l (28 - (e + l)) inc o tag k j (by omega) hj]
  constructor
  · have heval : ∀ R : Nat,
        evalPoly (R : Int) (pair.1.getD k []) =
        ∑ j ∈ range (k + e + l + 1), (K u b k e l inc o 0 j : Int) * (R : Int) ^ j := by
      intro R
      rw [(combineAtL_eval hel hs0 hs2 hs4 k (by omega) o R).1, ← channelPoly, hlen]
      simp only [poly, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      refine sum_congr rfl fun j hj => ?_
      rw [hK 0 j (Nat.le_of_lt_succ (mem_range.mp hj))]
    exact poly_coeff_eq_of_eval_eq _ _ _ heval s (Nat.lt_succ_of_le hs)
  · have heval : ∀ R : Nat,
        evalPoly (R : Int) (pair.2.getD k []) =
        ∑ j ∈ range (k + e + l + 1), ((K u b k e l inc o 1 j + K u b k e l inc o 2 j : Nat) : Int) * (R : Int) ^ j := by
      intro R
      rw [(combineAtL_eval hel hs0 hs2 hs4 k (by omega) o R).2, ← channelPoly, ← channelPoly, hlen]
      simp only [poly, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ← sum_add_distrib, ← add_mul]
      refine sum_congr rfl fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [hK 1 j hj', hK 2 j hj', Nat.cast_add]
    simpa [Nat.cast_add] using poly_coeff_eq_of_eval_eq _ _ _ heval s (Nat.lt_succ_of_le hs)

/-! ### 6. Zero-rate lemmas for `inc = true` (`f ∈ {1,2,3}`) and `e > 0` (`f ∈ {1,2}`) -/

private theorem K_eq_zero_of_inc_lt {u b k e l s : Nat} {o : Bool} (tag : Fin 3)
    (h : k + e + l ≤ 28) (hs : s ≤ k + e + l) (hst : 0 < starts u b) :
    K u b k e l true o tag.val s = 0 := by
  have hzero : ∀ R : Nat, channelEval u b k (lanes e l) true o tag R = 0 := by
    intro R
    have hcalc : ∀ v a c r, PairLite.calcSum u b k (lanes e l) v R (mask4 true a c r) (mask4 a c r o) = 0 := by
      intro v a c r
      rw [pairLite_calcSum_expand]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun z _ => sum_eq_zero fun w _ =>
        mul_eq_zero_of_right _ (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_))
      simp [PairLite.reserve, hst]
    have h1 := channelEval_expand u b k e l true o R
    fin_cases tag
    · have := h1.1; simp at this; exact Int.ofNat_eq_zero.mp this
    · have := h1.2; simp [hcalc] at this; omega
    · have := h1.2; simp [hcalc] at this; omega
  have hlen : populationSize k (lanes e l) = k + e + l := by simp [populationSize, lanes]; omega
  have hpoly := channelPoly u b k (lanes e l) true o tag 1
  rw [hzero 1, hlen] at hpoly
  have hcs : channel u b k (lanes e l) true o s tag = 0 := by
    have hle := Finset.single_le_sum (f := fun j => channel u b k (lanes e l) true o j tag * 1 ^ j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hs))
    simp only [one_pow, mul_one] at hle
    exact Nat.eq_zero_of_le_zero (hle.trans_eq hpoly)
  rw [← Direct.rate_eq tag h hs, Direct.rate_fetch tag h hs,
    fetchEq u b e l (28 - (e + l)) true o tag k s (by omega) hs, hcs]

private theorem K_eq_zero_of_e_pos_low_zero {u b k e l s : Nat} {inc o : Bool} (tag : Fin 3)
    (h : k + e + l ≤ 28) (hs : s ≤ k + e + l)
    (h0 : 0 < starts u b) (h1 : 1 < starts u b) (he : 0 < e) :
    K u b k e l inc o tag.val s = 0 := by
  have hzero : ∀ R : Nat, channelEval u b k (lanes e l) inc o tag R = 0 := by
    intro R
    have hcalc : ∀ v a c r, PairLite.calcSum u b k (lanes e l) v R (mask4 inc a c r) (mask4 a c r o) = 0 := by
      intro v a c r
      rw [pairLite_calcSum_expand]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun z _ => sum_eq_zero fun w _ =>
        mul_eq_zero_of_right _ (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_))
      by_cases hfm : FastEnd.fastMass b x y z w = 0
      · simp [hfm]
      · cases inc
        · cases a
          · simp [hfm, PairLite.factorAt, h0, h1, roleCount, mask4, zero_pow (Nat.ne_of_gt he)]
          · simp [hfm, PairLite.reserve, h1]
        · simp [hfm, PairLite.reserve, h0]
    have hex := channelEval_expand u b k e l inc o R
    fin_cases tag
    · have := hex.1; simp [hcalc] at this; exact Int.ofNat_eq_zero.mp this
    · have := hex.2; simp [hcalc] at this; omega
    · have := hex.2; simp [hcalc] at this; omega
  have hlen : populationSize k (lanes e l) = k + e + l := by simp [populationSize, lanes]; omega
  have hpoly := channelPoly u b k (lanes e l) inc o tag 1
  rw [hzero 1, hlen] at hpoly
  have hcs : channel u b k (lanes e l) inc o s tag = 0 := by
    have hle := Finset.single_le_sum (f := fun j => channel u b k (lanes e l) inc o j tag * 1 ^ j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hs))
    simp only [one_pow, mul_one] at hle
    exact Nat.eq_zero_of_le_zero (hle.trans_eq hpoly)
  rw [← Direct.rate_eq tag h hs, Direct.rate_fetch tag h hs,
    fetchEq u b e l (28 - (e + l)) inc o tag k s (by omega) hs, hcs]

/-! ### 7. Connecting `checkChannel` to `Bank.column` (`Certified`) and `poolColumn` (`Pooled`) -/

private theorem bank_check_of_le {T : Bank.Table} {pos n : Nat} {r : Nat → Nat}
    (h : ∀ s < n, r s ≤ Bank.read T pos s) : Bank.check T pos r n = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Bank.check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ih (fun s hs => h s (by omega)), h m (by omega)⟩

private theorem bank_every_of_forall {p : Nat → Bool} {n : Nat}
    (h : ∀ k < n, p k = true) : Bank.every p n = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Bank.every, Bool.and_eq_true]
    exact ⟨ih (fun k hk => h k (by omega)), h m (by omega)⟩

private theorem bank_digit_eq_K {f k e l s : Nat} {i o : Bool} (hf : f ≤ 5)
    (h : (f = 0 ∧ e + l = 0 ∧ k ≤ 28) ∨ (1 ≤ f ∧ k + e + l ≤ 10)) (hs : s ≤ k + e + l)
    (tag : Fin 3) :
    Bank.digit f k e l i o tag.val s = K (Bank.width f) (Bank.block f) k e l i o tag.val s := by
  have hu : Bank.width f = 16 ∨ Bank.width f = 32 ∨ Bank.width f = 64 := by
    unfold Bank.width; split_ifs <;> simp
  have hidx : Bank.index (Bank.width f) (Bank.block f) = f := by
    interval_cases f <;> decide
  have hcond : (Bank.block f = 0 ∧ e + l = 0 ∧ k ≤ 28) ∨ (Bank.block f ≠ 0 ∧ k + e + l ≤ 10) := by
    rcases h with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨rfl, h1, h2⟩
    · exact Or.inr ⟨by unfold Bank.block; split_ifs <;> omega, h2⟩
  have hd := Bank.digit_eq (u := Bank.width f) (b := Bank.block f) (i := i) (o := o) tag hu hcond hs
  rw [hidx] at hd
  exact hd.trans (Direct.rate_eq tag (by rcases h with ⟨_, h1, h2⟩ | ⟨_, h2⟩ <;> omega) hs)

private theorem combined_eq_binom_K {f k d s : Nat} {i o : Bool} (hf : 1 ≤ f) (hf5 : f ≤ 5)
    (hkd : k + d ≤ 28) (hs : s ≤ k + d) :
    combined f k d i o s =
      ∑ e ∈ range (d + 1), d.choose e *
        (K (Bank.width f) (Bank.block f) k e (d - e) i o 0 s +
         (K (Bank.width f) (Bank.block f) k e (d - e) i o 1 s +
          K (Bank.width f) (Bank.block f) k e (d - e) i o 2 s)) := by
  dsimp only [combined]
  rw [Gather.combined i o (Direct.agrees _ _) hkd hs]
  simp only [Blend.combine, sumRow]
  refine sum_congr rfl fun e he => ?_
  have hed : e ≤ d := Nat.le_of_lt_succ (mem_range.mp he)
  have hkel : k + e + (d - e) ≤ 28 := by omega
  have hsl : s ≤ k + e + (d - e) := by omega
  congr 1
  unfold Blend.three atCell
  have hfetch (tag : Fin 3) :
      fetch (Bank.width f) (Bank.block f) e (d - e) (28 - (e + (d - e))) i o tag k s =
        K (Bank.width f) (Bank.block f) k e (d - e) i o tag.val s := by
    rw [← Direct.rate_fetch tag hkel hsl, Direct.rate_eq tag hkel hsl]
  simp only [Direct.deck, Nat.add_sub_of_le hed]
  rw [show (⟨0 % 3, by omega⟩ : Fin 3) = 0 from rfl,
      show (⟨1 % 3, by omega⟩ : Fin 3) = 1 from rfl,
      show (⟨2 % 3, by omega⟩ : Fin 3) = 2 from rfl]
  simp only [← Nat.add_sub_of_le hed]
  rw [hfetch 0, hfetch 1, hfetch 2]

private theorem loopLStep_sound {Tdet : Bank.Table} {f e : Nat} {inc : Bool}
    (hf : f ≤ 5) (he : e ≤ 28) :
    let u := Bank.width f
    let b := Bank.block f
    ∀ (rem l0 : Nat)
      (cT cFFT cFFF cFTT cFTF : List (OuterZW × PolyVec))
      (w1 w2 w3 w4 : UhSlice)
      (pF pT pF' pT' : List PolyVec),
      l0 + rem ≤ (if f = 0 then 1 else 28 - e + 1) →
      pF.length = 29 → pT.length = 29 →
      (¬inc → itemsMatch u b e l0 true false false false cT) →
      (∀ a c : Bool, ((if inc then 2 else 0) + (if a then 2 else 0)) ≤ e →
        ¬(a ∧ 1 < starts u b) →
        itemsMatch u b e l0 false inc a c
          (match a, c with | false, true => cFFT | false, false => cFFF | true, true => cFTT | true, false => cFTF)) →
      (1 ≤ l0 → uhSliceSpec u b e (l0 - 1) inc w1) →
      (2 ≤ l0 → uhSliceSpec u b e (l0 - 2) inc w2) →
      (3 ≤ l0 → uhSliceSpec u b e (l0 - 3) inc w3) →
      (4 ≤ l0 → uhSliceSpec u b e (l0 - 4) inc w4) →
      loopLStep Tdet f (gridRadix b) (gridStarts u b) e (28 - e) inc rem l0
        cT cFFT cFFF cFTT cFTF w1 w2 w3 w4 pF pT = some (pF', pT') →
      pF'.length = 29 ∧ pT'.length = 29 ∧
      (∀ l, l0 ≤ l → l < l0 + rem →
        ((f = 0 ∧ e + l = 0) ∨ (1 ≤ f ∧ e + l ≤ 10)) →
        Bank.column Tdet f e l inc = true) ∧
      (∀ d < 29, ∀ k ≤ 28 - d, ∀ s ≤ k + d,
        ((pF'.getD d []).getD k []).getD s 0 =
          ((pF.getD d []).getD k []).getD s 0 +
          (if f ≠ 0 ∧ e + l0 ≤ d ∧ d < e + l0 + rem then
            ((d.choose e * (K u b k e (d - e) inc false 0 s +
              (K u b k e (d - e) inc false 1 s + K u b k e (d - e) inc false 2 s)) : Nat) : Int)
          else 0) ∧
        ((pT'.getD d []).getD k []).getD s 0 =
          ((pT.getD d []).getD k []).getD s 0 +
          (if f ≠ 0 ∧ e + l0 ≤ d ∧ d < e + l0 + rem then
            ((d.choose e * (K u b k e (d - e) inc true 0 s +
              (K u b k e (d - e) inc true 1 s + K u b k e (d - e) inc true 2 s)) : Nat) : Int)
          else 0)) := by
  intro u b rem
  induction rem with
  | zero =>
    intro l0 cT cFFT cFFF cFTT cFTF w1 w2 w3 w4 pF pT pF' pT' _ hpF hpT _ _ _ _ _ _ hstep
    unfold loopLStep at hstep
    injection hstep with hpair
    injection hpair with h1 h2
    subst h1; subst h2
    refine ⟨hpF, hpT, fun _ hl0 hl1 => by omega, fun d _ k _ s _ => ?_⟩
    simp [show ¬(f ≠ 0 ∧ e + l0 ≤ d ∧ d < e + l0 + 0) by omega]
  | succ rem ih =>
    intro l0 cT cFFT cFFF cFTT cFTF w1 w2 w3 w4 pF pT pF' pT' hlim hpF hpT hT hF hw1 hw2 hw3 hw4 hstep
    unfold loopLStep at hstep
    dsimp only at hstep
    split_ifs at hstep with hdet
    · cases hstep
    · have hdet_true :
          (if (f == 0 && e + l0 == 0) || (f > 0 && e + l0 ≤ 10) then
            checkDetailPair Tdet f e l0 inc
              (combineAtL e l0 inc (evalUhSlice (gridRadix b) (gridStarts u b) e l0 inc cT
                (fun a c => match a, c with | false, true => cFFT | false, false => cFFF | true, true => cFTT | true, false => cFTF)) w2 w4).1.1
              (combineAtL e l0 inc (evalUhSlice (gridRadix b) (gridStarts u b) e l0 inc cT
                (fun a c => match a, c with | false, true => cFFT | false, false => cFFF | true, true => cFTT | true, false => cFTF)) w2 w4).1.2
              (combineAtL e l0 inc (evalUhSlice (gridRadix b) (gridStarts u b) e l0 inc cT
                (fun a c => match a, c with | false, true => cFFT | false, false => cFFF | true, true => cFTT | true, false => cFTF)) w2 w4).2.1
              (combineAtL e l0 inc (evalUhSlice (gridRadix b) (gridStarts u b) e l0 inc cT
                (fun a c => match a, c with | false, true => cFFT | false, false => cFFF | true, true => cFTT | true, false => cFTF)) w2 w4).2.2
          else true) = true := by
        simpa using hdet
      set s0 := evalUhSlice (gridRadix b) (gridStarts u b) e l0 inc cT
        (fun a c => match a, c with | false, true => cFFT | false, false => cFFF | true, true => cFTT | true, false => cFTF)
      have hs0 : uhSliceSpec u b e l0 inc s0 := evalUhSlice_spec hT hF
      have hel0 : e + l0 ≤ 28 := by split_ifs at hlim <;> omega
      -- Column bound at `l0`
      have hcol0 : ((f = 0 ∧ e + l0 = 0) ∨ (1 ≤ f ∧ e + l0 ≤ 10)) → Bank.column Tdet f e l0 inc = true := by
        intro hcond
        have hif : ((f == 0 && e + l0 == 0) || (f > 0 && e + l0 ≤ 10)) = true := by
          rcases hcond with ⟨rfl, h0⟩ | ⟨h1, h2⟩ <;> simp [h0, h1, h2]
        rw [if_pos hif] at hdet_true
        unfold checkDetailPair at hdet_true
        have hdet_k := checkDetailGo_ok Tdet f e l0 inc (if f == 0 then 29 else 11 - (e + l0)) 0 _ _ _ _ hdet_true
        unfold Bank.column
        refine bank_every_of_forall fun k hk => ?_
        have hk' : k < (if f == 0 then 29 else 11 - (e + l0)) := by
          by_cases hf0 : f = 0 <;> simp_all
        obtain ⟨heF, hoF, heT, hoT⟩ := hdet_k k (Nat.zero_le _) (by simpa using hk')
        have hkel : k + e + l0 ≤ 28 := by
          rcases hcond with ⟨rfl, h0⟩ | ⟨h1, h2⟩ <;> simp_all <;> omega
        have hrow (o : Bool) (hpe : checkPolyLe Tdet (Bank.fine f k e l0 inc o 0) ((if o then (combineAtL e l0 inc s0 w2 w4).2.1 else (combineAtL e l0 inc s0 w2 w4).1.1).getD k []) (k + e + l0 + 1) = true)
            (hpo : checkPolyLe Tdet (Bank.fine f k e l0 inc o 2) ((if o then (combineAtL e l0 inc s0 w2 w4).2.2 else (combineAtL e l0 inc s0 w2 w4).1.2).getD k []) (k + e + l0 + 1) = true) :
            Bank.compareRow Tdet f k e l0 inc o = true := by
          unfold Bank.compareRow
          rw [Bool.and_eq_true]
          have hcond' : (f = 0 ∧ e + l0 = 0 ∧ k ≤ 28) ∨ (1 ≤ f ∧ k + e + l0 ≤ 10) := by
            rcases hcond with ⟨rfl, h0⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨rfl, h0, by simp_all; omega⟩
            · exact Or.inr ⟨h1, by simp_all; omega⟩
          constructor
          · refine bank_check_of_le fun s hs => ?_
            have hs' : s ≤ k + e + l0 := Nat.le_of_lt_succ hs
            rw [bank_digit_eq_K hf hcond' hs' 0]
            have hle := (checkPolyLe_ok hpe s hs).2
            have hce := (combineAtL_coeff_eq hel0 hs0 hw2 hw4 k hkel o s hs').1
            cases o <;> simpa [hce] using hle
          · refine bank_check_of_le fun s hs => ?_
            have hs' : s ≤ k + e + l0 := Nat.le_of_lt_succ hs
            rw [bank_digit_eq_K hf hcond' hs' 1, bank_digit_eq_K hf hcond' hs' 2]
            have hle := (checkPolyLe_ok hpo s hs).2
            have hco := (combineAtL_coeff_eq hel0 hs0 hw2 hw4 k hkel o s hs').2
            cases o <;> simpa [hco] using hle
        rw [Bool.and_eq_true]
        exact ⟨hrow false (by simpa using heF) (by simpa using hoF),
               hrow true (by simpa using heT) (by simpa using hoT)⟩
      -- Pool update at `d0 = e + l0`
      set pF1 := if f == 0 then pF else listModify pF (e + l0)
        (fun cur => addVec cur (scaleVec (chooseNat (e + l0) e : Int)
          (addVec (combineAtL e l0 inc s0 w2 w4).1.1 (combineAtL e l0 inc s0 w2 w4).1.2)))
      set pT1 := if f == 0 then pT else listModify pT (e + l0)
        (fun cur => addVec cur (scaleVec (chooseNat (e + l0) e : Int)
          (addVec (combineAtL e l0 inc s0 w2 w4).2.1 (combineAtL e l0 inc s0 w2 w4).2.2)))
      have hpF1_len : pF1.length = 29 := by
        unfold pF1; split_ifs <;> simp [length_listModify, hpF]
      have hpT1_len : pT1.length = 29 := by
        unfold pT1; split_ifs <;> simp [length_listModify, hpT]
      have hupd (o : Bool) (d : Nat) (hd : d < 29) (k : Nat) (hk : k ≤ 28 - d) (s : Nat) (hs : s ≤ k + d) :
          (((if o then pT1 else pF1).getD d []).getD k []).getD s 0 =
          (((if o then pT else pF).getD d []).getD k []).getD s 0 +
          (if f ≠ 0 ∧ d = e + l0 then
            ((d.choose e * (K u b k e (d - e) inc o 0 s +
              (K u b k e (d - e) inc o 1 s + K u b k e (d - e) inc o 2 s)) : Nat) : Int)
          else 0) := by
        have hget_add (v1 v2 : PolyVec) : ((addVec v1 v2).getD k []).getD s 0 =
            (v1.getD k []).getD s 0 + (v2.getD k []).getD s 0 := by
          have h1 : ∀ (a b : Poly) (j : Nat), (addPoly a b).getD j 0 = a.getD j 0 + b.getD j 0 := by
            intro a; induction a with
            | nil => intro b j; simp [addPoly]
            | cons x xs ih => intro b j; cases b with
              | nil => simp [addPoly]
              | cons y ys => cases j <;> simp [addPoly, ih]
          have h2 : ∀ (v1 v2 : PolyVec) (i : Nat), (addVec v1 v2).getD i [] = addPoly (v1.getD i []) (v2.getD i []) := by
            intro v1; induction v1 with
            | nil => intro v2 i; simp [addVec, addPoly]
            | cons x xs ih => intro v2 i; cases v2 with
              | nil => cases i <;> simp [addVec, addPoly]
              | cons y ys => cases i <;> simp [addVec, ih]
          rw [h2, h1]
        have hget_scale (c : Int) (v : PolyVec) : ((scaleVec c v).getD k []).getD s 0 =
            c * (v.getD k []).getD s 0 := by
          have h1 : ∀ (a : Poly) (j : Nat), (scalePoly c a).getD j 0 = c * a.getD j 0 := by
            intro a; induction a with
            | nil => intro j; simp [scalePoly]
            | cons x xs ih => intro j; cases j <;> simp [scalePoly, ih]
          unfold scaleVec
          split_ifs with h0 h1'
          · simp only [beq_iff_eq] at h0; simp [h0]
          · simp only [beq_iff_eq] at h1'; simp [h1']
          · induction v generalizing k with
            | nil => simp
            | cons x xs ih => cases k <;> simp [h1, ih]
        by_cases hf0 : f = 0
        · cases o <;> simp [pF1, pT1, hf0]
        · have hne0 : (f == 0) = false := beq_false_of_ne hf0
          cases o
          · simp only [if_false, pF1, hne0]
            rw [getD_listModify pF (e + l0) d _ [] (by omega)]
            by_cases hdeq : d = e + l0
            · subst hdeq
              rw [if_pos rfl, if_pos ⟨hf0, rfl⟩, hget_add, hget_scale, hget_add,
                chooseNat_eq (e + l0) (by omega) e (by omega)]
              have hc := combineAtL_coeff_eq hel0 hs0 hw2 hw4 k (by omega) false s (by omega)
              simp only [if_false] at hc
              rw [hc.1, hc.2, Nat.add_sub_cancel_left]
              push_cast; ring
            · simp [hdeq]
          · simp only [if_true, pT1, hne0]
            rw [getD_listModify pT (e + l0) d _ [] (by omega)]
            by_cases hdeq : d = e + l0
            · subst hdeq
              rw [if_pos rfl, if_pos ⟨hf0, rfl⟩, hget_add, hget_scale, hget_add,
                chooseNat_eq (e + l0) (by omega) e (by omega)]
              have hc := combineAtL_coeff_eq hel0 hs0 hw2 hw4 k (by omega) true s (by omega)
              simp only [if_true] at hc
              rw [hc.1, hc.2, Nat.add_sub_cancel_left]
              push_cast; ring
            · simp [hdeq]
      -- Finish either `rem = 0` or inductive step `rem > 0`
      cases rem with
      | zero =>
        simp only at hstep
        injection hstep with hpair
        injection hpair with h1 h2
        subst h1; subst h2
        refine ⟨hpF1_len, hpT1_len, fun l hl0 hl1 hc => ?_, fun d hd k hk s hs => ?_⟩
        · have : l = l0 := by omega
          subst this; exact hcol0 hc
        · have hiff : (f ≠ 0 ∧ e + l0 ≤ d ∧ d < e + l0 + 1) ↔ (f ≠ 0 ∧ d = e + l0) := by omega
          simp only [hiff]
          exact ⟨by simpa using hupd false d hd k hk s hs, by simpa using hupd true d hd k hk s hs⟩
      | succ rem' =>
        have hrec := ih (l0 + 1)
          (stepItems (28 - e - (l0 + 1)) cT)
          (stepItems (28 - e - (l0 + 1)) cFFT)
          (stepItems (28 - e - (l0 + 1)) cFFF)
          (stepItems (28 - e - (l0 + 1)) cFTT)
          (stepItems (28 - e - (l0 + 1)) cFTF)
          s0 w1 w2 w3 pF1 pT1 pF' pT'
          (by omega) hpF1_len hpT1_len
          (fun hni => stepItems_preserves (hT hni))
          (fun a c hde ha => by
            cases a <;> cases c <;> exact stepItems_preserves (hF _ _ hde ha))
          (fun _ => by simpa using hs0)
          (fun _ => by simpa using hw1 (by omega))
          (fun _ => by simpa using hw2 (by omega))
          (fun _ => by simpa using hw3 (by omega))
          hstep
        obtain ⟨hL1, hL2, hcols, hpool⟩ := hrec
        refine ⟨hL1, hL2, fun l hl0 hl1 hc => ?_, fun d hd k hk s hs => ?_⟩
        · by_cases heq : l = l0
          · subst heq; exact hcol0 hc
          · exact hcols l (by omega) (by omega) hc
        · obtain ⟨hpf, hpt⟩ := hpool d hd k hk s hs
          have huf := hupd false d hd k hk s hs
          have hut := hupd true d hd k hk s hs
          simp only [if_false] at huf; simp only [if_true] at hut
          rw [hpf, huf, hpt, hut]
          constructor <;> split_ifs <;> omega

private theorem loopEStep_sound {Tdet Tpool : Bank.Table} {f : Nat} {inc : Bool}
    (hf : f ≤ 5) :
    let u := Bank.width f
    let b := Bank.block f
    let g := buildBlockGrid b
    let ozF := buildOuterZW g u b false inc
    let ozT := if inc then [] else buildOuterZW g u b true inc
    ∀ (rem e0 : Nat) (poolF poolT : List PolyVec),
      e0 + rem = (if f ≤ 2 then 1 else 29) →
      poolF.length = 29 → poolT.length = 29 →
      (∀ d < 29, ∀ k ≤ 28 - d, ∀ s ≤ k + d,
        ((poolF.getD d []).getD k []).getD s 0 =
          (if f = 0 then 0 else ∑ e ∈ range (min e0 (d + 1)),
            ((d.choose e * (K u b k e (d - e) inc false 0 s +
              (K u b k e (d - e) inc false 1 s + K u b k e (d - e) inc false 2 s)) : Nat) : Int)) ∧
        ((poolT.getD d []).getD k []).getD s 0 =
          (if f = 0 then 0 else ∑ e ∈ range (min e0 (d + 1)),
            ((d.choose e * (K u b k e (d - e) inc true 0 s +
              (K u b k e (d - e) inc true 1 s + K u b k e (d - e) inc true 2 s)) : Nat) : Int))) →
      loopEStep Tdet Tpool f (gridRadix b) (gridStarts u b) inc ozF ozT rem e0 poolF poolT = true →
      (∀ e l, e0 ≤ e → e < e0 + rem →
        ((f = 0 ∧ e + l = 0) ∨ (1 ≤ f ∧ e + l ≤ 10)) →
        Bank.column Tdet f e l inc = true) ∧
      (1 ≤ f → ∀ d ≤ 28, ∀ o, poolColumn Tpool f d inc o = true) := by
  intro u b g ozF ozT rem
  induction rem with
  | zero =>
    intro e0 poolF poolT he0 _ _ hpool hstep
    unfold loopEStep at hstep
    refine ⟨fun _ _ h1 h2 => by omega, fun hf1 d hd o => ?_⟩
    have hne0 : (f == 0) = false := beq_false_of_ne (by omega)
    rw [if_neg (by simpa using hne0)] at hstep
    unfold checkPoolTableAcc at hstep
    have hpd := checkPoolD_ok Tpool f inc poolF poolT 29 0 hstep d (Nat.zero_le _) (by omega)
    have hpk := checkPoolK_ok Tpool f d inc (29 - d) 0 _ _ hpd
    unfold poolColumn
    refine bank_every_of_forall fun k hk => ?_
    obtain ⟨hpf, hpt⟩ := hpk k (Nat.zero_le _) (by simpa using hk)
    refine bank_check_of_le fun s hs => ?_
    have hs' : s ≤ k + d := Nat.le_of_lt_succ hs
    rw [combined_eq_binom_K hf1 hf (by omega) hs']
    have hacc := hpool d (by omega) k (by omega) s hs'
    have hsum_eq (o' : Bool) :
        (∑ e ∈ range (min e0 (d + 1)),
          ((d.choose e * (K u b k e (d - e) inc o' 0 s +
            (K u b k e (d - e) inc o' 1 s + K u b k e (d - e) inc o' 2 s)) : Nat) : Int)) =
        ((∑ e ∈ range (d + 1), d.choose e *
          (K u b k e (d - e) inc o' 0 s +
           (K u b k e (d - e) inc o' 1 s + K u b k e (d - e) inc o' 2 s)) : Nat) : Int) := by
      rw [Nat.cast_sum]
      by_cases hf2 : f ≤ 2
      · have he01 : e0 = 1 := by simp [hf2] at he0; omega
        rw [he01, Nat.min_eq_left (by omega)]
        symm
        refine sum_subset (range_mono (by omega)) fun e he hnot => ?_
        have hepos : 0 < e := by simp only [mem_range] at hnot; omega
        have hst0 : 0 < starts u b := by
          unfold u b Bank.width Bank.block starts; interval_cases f <;> decide
        have hst1 : 1 < starts u b := by
          unfold u b Bank.width Bank.block starts; interval_cases f <;> decide
        have hed : e ≤ d := Nat.le_of_lt_succ (mem_range.mp he)
        rw [K_eq_zero_of_e_pos_low_zero 0 (by omega) (by omega) hst0 hst1 hepos,
            K_eq_zero_of_e_pos_low_zero 1 (by omega) (by omega) hst0 hst1 hepos,
            K_eq_zero_of_e_pos_low_zero 2 (by omega) (by omega) hst0 hst1 hepos]
        simp
      · have he029 : e0 = 29 := by simp [hf2] at he0; omega
        rw [he029, Nat.min_eq_right (by omega)]
    cases o
    · have hle := (checkPolyLe_ok (by simpa using hpf) s hs).2
      rw [hacc.1, if_neg (by omega), hsum_eq false, Int.toNat_natCast] at hle
      exact hle
    · have hle := (checkPolyLe_ok (by simpa using hpt) s hs).2
      rw [hacc.2, if_neg (by omega), hsum_eq true, Int.toNat_natCast] at hle
      exact hle
  | succ rem ih =>
    intro e0 poolF poolT he0 hpF hpT hpool hstep
    unfold loopEStep at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · rename_i pF' pT' hloopL
      have he0_le : e0 ≤ 28 := by split_ifs at he0 <;> omega
      -- Verify initial `itemsMatch` at `uh = 0`
      have hT0 : ¬inc → itemsMatch u b e0 0 true false false false
          (if inc then [] else ozT.map fun oz => (oz, (computeInnerPair oz (28 - e0) e0 false).2)) := by
        intro hni
        have hni' : inc = false := Bool.eq_false_iff.mpr hni
        subst hni'
        refine ⟨by simp [ozT, List.map_map, Function.comp], fun item hitem k hk R => ?_⟩
        simp only [if_false, List.mem_map] at hitem
        rcases hitem with ⟨oz, hoz, rfl⟩
        have h1 := computeInnerPair_eval u b e0 true false false false he0_le oz hoz k (by omega) R
        simpa [ozT] using h1
      have hF0 : ∀ a c : Bool, ((if inc then 2 else 0) + (if a then 2 else 0)) ≤ e0 →
          ¬(a ∧ 1 < starts u b) →
          itemsMatch u b e0 0 false inc a c
            (match a, c with
             | false, true => (if (if inc then 2 else 0) > e0 then [] else ozF.map fun oz => let p := computeInnerPair oz (28 - e0) (e0 - (if inc then 2 else 0)) false; (oz, p.1, p.2)).map fun (oz, cT, _) => (oz, cT)
             | false, false => (if (if inc then 2 else 0) > e0 then [] else ozF.map fun oz => let p := computeInnerPair oz (28 - e0) (e0 - (if inc then 2 else 0)) false; (oz, p.1, p.2)).map fun (oz, _, cF) => (oz, cF)
             | true, true => (if (if inc then 2 else 0) + 2 > e0 || 1 < gridStarts u b then [] else ozF.map fun oz => let p := computeInnerPair oz (28 - e0) (e0 - ((if inc then 2 else 0) + 2)) true; (oz, p.1, p.2)).map fun (oz, cT, _) => (oz, cT)
             | true, false => (if (if inc then 2 else 0) + 2 > e0 || 1 < gridStarts u b then [] else ozF.map fun oz => let p := computeInnerPair oz (28 - e0) (e0 - ((if inc then 2 else 0) + 2)) true; (oz, p.1, p.2)).map fun (oz, _, cF) => (oz, cF)) := by
        intro a c hde ha
        cases a
        · have hnotgt : ¬((if inc then 2 else 0) > e0) := by omega
          cases c <;>
            refine ⟨by simp [hnotgt, ozF, List.map_map, Function.comp], fun item hitem k hk R => ?_⟩
          · simp only [hnotgt, if_false, List.mem_map] at hitem
            rcases hitem with ⟨⟨oz, cT, cF⟩, hmem, rfl⟩
            simp only [List.mem_map] at hmem
            rcases hmem with ⟨oz', hoz', heq⟩
            injection heq with h1 h2 h3; subst h1; subst h3
            simpa using computeInnerPair_eval u b e0 false inc false false he0_le oz' hoz' k (by omega) R
          · simp only [hnotgt, if_false, List.mem_map] at hitem
            rcases hitem with ⟨⟨oz, cT, cF⟩, hmem, rfl⟩
            simp only [List.mem_map] at hmem
            rcases hmem with ⟨oz', hoz', heq⟩
            injection heq with h1 h2 h3; subst h1; subst h2
            simpa using computeInnerPair_eval u b e0 false inc false true he0_le oz' hoz' k (by omega) R
        · have hcond : ((decide ((if inc then 2 else 0) + 2 > e0) || decide (1 < gridStarts u b)) = false) := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gridStarts_eq]
            exact ⟨by omega, fun h => ha ⟨rfl, h⟩⟩
          cases c <;>
            refine ⟨by simp [hcond, ozF, List.map_map, Function.comp], fun item hitem k hk R => ?_⟩
          · simp only [hcond, Bool.false_eq_true, if_false, List.mem_map] at hitem
            rcases hitem with ⟨⟨oz, cT, cF⟩, hmem, rfl⟩
            simp only [List.mem_map] at hmem
            rcases hmem with ⟨oz', hoz', heq⟩
            injection heq with h1 h2 h3; subst h1; subst h3
            simpa using computeInnerPair_eval u b e0 false inc true false he0_le oz' hoz' k (by omega) R
          · simp only [hcond, Bool.false_eq_true, if_false, List.mem_map] at hitem
            rcases hitem with ⟨⟨oz, cT, cF⟩, hmem, rfl⟩
            simp only [List.mem_map] at hmem
            rcases hmem with ⟨oz', hoz', heq⟩
            injection heq with h1 h2 h3; subst h1; subst h2
            simpa using computeInnerPair_eval u b e0 false inc true true he0_le oz' hoz' k (by omega) R
      have hl_res := loopLStep_sound hf he0_le
        (if f == 0 then 1 else 28 - e0 + 1) 0 _ _ _ _ _
        emptyUhSlice emptyUhSlice emptyUhSlice emptyUhSlice poolF poolT pF' pT'
        (by by_cases hf0 : f = 0 <;> simp [hf0]) hpF hpT hT0 hF0
        (by omega) (by omega) (by omega) (by omega) hloopL
      obtain ⟨hpF'_len, hpT'_len, hcols0, hpool'⟩ := hl_res
      have hpool_next : ∀ d < 29, ∀ k ≤ 28 - d, ∀ s ≤ k + d,
          ((pF'.getD d []).getD k []).getD s 0 =
            (if f = 0 then 0 else ∑ e ∈ range (min (e0 + 1) (d + 1)),
              ((d.choose e * (K u b k e (d - e) inc false 0 s +
                (K u b k e (d - e) inc false 1 s + K u b k e (d - e) inc false 2 s)) : Nat) : Int)) ∧
          ((pT'.getD d []).getD k []).getD s 0 =
            (if f = 0 then 0 else ∑ e ∈ range (min (e0 + 1) (d + 1)),
              ((d.choose e * (K u b k e (d - e) inc true 0 s +
                (K u b k e (d - e) inc true 1 s + K u b k e (d - e) inc true 2 s)) : Nat) : Int)) := by
        intro d hd k hk s hs
        obtain ⟨h1, h2⟩ := hpool' d hd k hk s hs
        obtain ⟨ho1, ho2⟩ := hpool d hd k hk s hs
        by_cases hf0 : f = 0
        · simp [h1, h2, ho1, ho2, hf0]
        · have hne0 : (f == 0) = false := beq_false_of_ne hf0
          simp only [hne0, Bool.false_eq_true, if_false, add_zero, hf0] at h1 h2 ho1 ho2 ⊢
          by_cases hed : e0 ≤ d
          · have hmin1 : min e0 (d + 1) = e0 := Nat.min_eq_left (by omega)
            have hmin2 : min (e0 + 1) (d + 1) = e0 + 1 := Nat.min_eq_left (by omega)
            have hcond : (f ≠ 0 ∧ e0 ≤ d ∧ d < e0 + (28 - e0 + 1)) := ⟨hf0, hed, by omega⟩
            rw [h1, ho1, h2, ho2, hmin1, hmin2, if_pos hcond, if_pos hcond, sum_range_succ, sum_range_succ]
            exact ⟨rfl, rfl⟩
          · have hmin1 : min e0 (d + 1) = d + 1 := Nat.min_eq_right (by omega)
            have hmin2 : min (e0 + 1) (d + 1) = d + 1 := Nat.min_eq_right (by omega)
            have hcond : ¬(f ≠ 0 ∧ e0 ≤ d ∧ d < e0 + (28 - e0 + 1)) := by omega
            rw [h1, ho1, h2, ho2, hmin1, hmin2, if_neg hcond, if_neg hcond, add_zero, add_zero]
            exact ⟨rfl, rfl⟩
      obtain ⟨hcols_rest, hpool_final⟩ := ih (e0 + 1) pF' pT' (by omega) hpF'_len hpT'_len hpool_next hstep
      refine ⟨fun e l he1 he2 hcond => ?_, hpool_final⟩
      by_cases heq : e = e0
      · subst heq
        have hl_lt : l < 0 + (if f == 0 then 1 else 28 - e + 1) := by
          rcases hcond with ⟨rfl, h0⟩ | ⟨h1, h2⟩ <;> simp_all <;> omega
        exact hcols0 l (Nat.zero_le _) hl_lt hcond
      · exact hcols_rest e l (by omega) (by omega) hcond

theorem checkChannel_sound {Tdet Tpool : Bank.Table} {f : Nat} {inc : Bool}
    (hf : f ≤ 5)
    (hok : checkChannel (buildBlockGrid (Bank.block f)) Tdet Tpool f inc = true) :
    ((f = 0 → inc = false → Bank.column Tdet 0 0 0 false = true) ∧
     (1 ≤ f → ∀ e l, e + l ≤ 10 → Bank.column Tdet f e l inc = true) ∧
     (1 ≤ f → ∀ d ≤ 28, ∀ o, poolColumn Tpool f d inc o = true)) := by
  have hu : (if f == 2 then 32 else if f == 3 then 64 else 16) = Bank.width f := by
    interval_cases f <;> rfl
  have hb : (if f == 0 then 0 else if f ≤ 3 then 1 else if f == 4 then 2 else 8) = Bank.block f := by
    interval_cases f <;> rfl
  unfold checkChannel at hok
  simp only [hu, hb] at hok
  have hres := loopEStep_sound (Tdet := Tdet) (Tpool := Tpool) (f := f) (inc := inc) hf
    (if f ≤ 2 then 1 else 29) 0 (List.replicate 29 []) (List.replicate 29 [])
    (by simp) (by simp) (by simp)
    (fun d hd k hk s hs => by
      simp [List.getD_eq_getElem?_getD, hd])
    hok
  obtain ⟨hcols, hpool⟩ := hres
  refine ⟨fun hf0 hinc => ?_, fun hf1 e l hel => ?_, hpool⟩
  · subst hf0; subst hinc
    exact hcols 0 0 (Nat.zero_le _) (by decide) (Or.inl ⟨rfl, rfl⟩)
  · by_cases hf2 : f ≤ 2
    · by_cases he0 : e = 0
      · subst he0
        exact hcols 0 l (Nat.zero_le _) (by simp [hf2]) (Or.inr ⟨hf1, hel⟩)
      · -- `f ∈ {1, 2}` and `e > 0`: `K = 0` so `Bank.column` holds trivially!
        unfold Bank.column
        refine bank_every_of_forall fun k hk => ?_
        have hne0 : f ≠ 0 := by omega
        have hk' : k < 11 - (e + l) := by simpa [hne0] using hk
        have hst0 : 0 < starts (Bank.width f) (Bank.block f) := by
          unfold Bank.width Bank.block starts; interval_cases f <;> decide
        have hst1 : 1 < starts (Bank.width f) (Bank.block f) := by
          unfold Bank.width Bank.block starts; interval_cases f <;> decide
        have hrow (o : Bool) : Bank.compareRow Tdet f k e l inc o = true := by
          unfold Bank.compareRow
          rw [Bool.and_eq_true]
          constructor
          · refine bank_check_of_le fun s hs => ?_
            rw [bank_digit_eq_K hf (Or.inr ⟨hf1, by omega⟩) (Nat.le_of_lt_succ hs) 0,
                K_eq_zero_of_e_pos_low_zero 0 (by omega) (Nat.le_of_lt_succ hs) hst0 hst1 (by omega)]
            exact Nat.zero_le _
          · refine bank_check_of_le fun s hs => ?_
            rw [bank_digit_eq_K hf (Or.inr ⟨hf1, by omega⟩) (Nat.le_of_lt_succ hs) 1,
                bank_digit_eq_K hf (Or.inr ⟨hf1, by omega⟩) (Nat.le_of_lt_succ hs) 2,
                K_eq_zero_of_e_pos_low_zero 1 (by omega) (Nat.le_of_lt_succ hs) hst0 hst1 (by omega),
                K_eq_zero_of_e_pos_low_zero 2 (by omega) (Nat.le_of_lt_succ hs) hst0 hst1 (by omega)]
            exact Nat.zero_le _
        rw [Bool.and_eq_true]
        exact ⟨hrow false, hrow true⟩
    · exact hcols e l (Nat.zero_le _) (by simp [hf2]; omega) (Or.inr ⟨hf1, hel⟩)

/-! ### 8. Top-level theorems: `fineCertified_of_checkTables` & `poolCertified_of_checkTables` -/

private theorem column_true_of_f13 (Tdet : Bank.Table) {f e l : Nat}
    (hf1 : 1 ≤ f) (hf3 : f ≤ 3) (hel : e + l ≤ 10) :
    Bank.column Tdet f e l true = true := by
  have hf5 : f ≤ 5 := by omega
  have hst0 : 0 < starts (Bank.width f) (Bank.block f) := by
    unfold Bank.width Bank.block starts; interval_cases f <;> decide
  unfold Bank.column
  refine bank_every_of_forall fun k hk => ?_
  have hne0 : f ≠ 0 := by omega
  have hk' : k < 11 - (e + l) := by simpa [hne0] using hk
  have hrow (o : Bool) : Bank.compareRow Tdet f k e l true o = true := by
    unfold Bank.compareRow
    rw [Bool.and_eq_true]
    constructor
    · refine bank_check_of_le fun s hs => ?_
      rw [bank_digit_eq_K hf5 (Or.inr ⟨hf1, by omega⟩) (Nat.le_of_lt_succ hs) 0,
          K_eq_zero_of_inc_lt 0 (by omega) (Nat.le_of_lt_succ hs) hst0]
      exact Nat.zero_le _
    · refine bank_check_of_le fun s hs => ?_
      rw [bank_digit_eq_K hf5 (Or.inr ⟨hf1, by omega⟩) (Nat.le_of_lt_succ hs) 1,
          bank_digit_eq_K hf5 (Or.inr ⟨hf1, by omega⟩) (Nat.le_of_lt_succ hs) 2,
          K_eq_zero_of_inc_lt 1 (by omega) (Nat.le_of_lt_succ hs) hst0,
          K_eq_zero_of_inc_lt 2 (by omega) (Nat.le_of_lt_succ hs) hst0]
      exact Nat.zero_le _
  rw [Bool.and_eq_true]
  exact ⟨hrow false, hrow true⟩

private theorem poolColumn_true_of_f13 (Tpool : Bank.Table) {f d : Nat}
    (hf1 : 1 ≤ f) (hf3 : f ≤ 3) (hd : d ≤ 28) (o : Bool) :
    poolColumn Tpool f d true o = true := by
  have hf5 : f ≤ 5 := by omega
  have hst0 : 0 < starts (Bank.width f) (Bank.block f) := by
    unfold Bank.width Bank.block starts; interval_cases f <;> decide
  unfold poolColumn
  refine bank_every_of_forall fun k hk => ?_
  refine bank_check_of_le fun s hs => ?_
  rw [combined_eq_binom_K hf1 hf5 (by omega) (Nat.le_of_lt_succ hs)]
  have h0 : ∀ e ∈ range (d + 1),
      d.choose e *
        (K (Bank.width f) (Bank.block f) k e (d - e) true o 0 s +
         (K (Bank.width f) (Bank.block f) k e (d - e) true o 1 s +
          K (Bank.width f) (Bank.block f) k e (d - e) true o 2 s)) = 0 := by
    intro e he
    have hed : e ≤ d := Nat.le_of_lt_succ (mem_range.mp he)
    rw [K_eq_zero_of_inc_lt 0 (by omega) (by omega) hst0,
        K_eq_zero_of_inc_lt 1 (by omega) (by omega) hst0,
        K_eq_zero_of_inc_lt 2 (by omega) (by omega) hst0]
    simp
  rw [Finset.sum_eq_zero h0]
  exact Nat.zero_le _

theorem fineCertified_of_checkTables {Tdet Tpool : Bank.Table}
    (h04 : checkTables04 Tdet Tpool = true) (h5 : checkTables5 Tdet Tpool = true) :
    Certified Tdet := by
  unfold checkTables04 at h04
  unfold checkTables5 at h5
  simp only [Bool.and_eq_true] at h04 h5
  have c0 := checkChannel_sound (f := 0) (by decide) h04.1.1.1.1.1
  have c1 := checkChannel_sound (f := 1) (by decide) h04.1.1.1.1.2
  have c2 := checkChannel_sound (f := 2) (by decide) h04.1.1.1.2
  have c3 := checkChannel_sound (f := 3) (by decide) h04.1.1.2
  have c4F := checkChannel_sound (f := 4) (by decide) h04.1.2
  have c4T := checkChannel_sound (f := 4) (by decide) h04.2
  have c5F := checkChannel_sound (f := 5) (by decide) h5.1
  have c5T := checkChannel_sound (f := 5) (by decide) h5.2
  refine ⟨c0.1 rfl rfl, fun f hf1 hf5 e l hel inc => ?_⟩
  interval_cases f
  · cases inc
    · exact c1.2.1 (by decide) e l hel
    · exact column_true_of_f13 Tdet (by decide) (by decide) hel
  · cases inc
    · exact c2.2.1 (by decide) e l hel
    · exact column_true_of_f13 Tdet (by decide) (by decide) hel
  · cases inc
    · exact c3.2.1 (by decide) e l hel
    · exact column_true_of_f13 Tdet (by decide) (by decide) hel
  · cases inc
    · exact c4F.2.1 (by decide) e l hel
    · exact c4T.2.1 (by decide) e l hel
  · cases inc
    · exact c5F.2.1 (by decide) e l hel
    · exact c5T.2.1 (by decide) e l hel

theorem poolCertified_of_checkTables {Tdet Tpool : Bank.Table}
    (h04 : checkTables04 Tdet Tpool = true) (h5 : checkTables5 Tdet Tpool = true) :
    Pooled Tpool := by
  unfold checkTables04 at h04
  unfold checkTables5 at h5
  simp only [Bool.and_eq_true] at h04 h5
  have c1 := checkChannel_sound (f := 1) (by decide) h04.1.1.1.1.2
  have c2 := checkChannel_sound (f := 2) (by decide) h04.1.1.1.2
  have c3 := checkChannel_sound (f := 3) (by decide) h04.1.1.2
  have c4F := checkChannel_sound (f := 4) (by decide) h04.1.2
  have c4T := checkChannel_sound (f := 4) (by decide) h04.2
  have c5F := checkChannel_sound (f := 5) (by decide) h5.1
  have c5T := checkChannel_sound (f := 5) (by decide) h5.2
  intro f hf1 hf5 d hd inc o
  interval_cases f
  · cases inc
    · exact c1.2.2 (by decide) d hd o
    · exact poolColumn_true_of_f13 Tpool (by decide) (by decide) hd o
  · cases inc
    · exact c2.2.2 (by decide) d hd o
    · exact poolColumn_true_of_f13 Tpool (by decide) (by decide) hd o
  · cases inc
    · exact c3.2.2 (by decide) d hd o
    · exact poolColumn_true_of_f13 Tpool (by decide) (by decide) hd o
  · cases inc
    · exact c4F.2.2 (by decide) d hd o
    · exact c4T.2.2 (by decide) d hd o
  · cases inc
    · exact c5F.2.2 (by decide) d hd o
    · exact c5T.2.2 (by decide) d hd o

#print axioms combineAtL_coeff_eq
#print axioms fineCertified_of_checkTables
#print axioms poolCertified_of_checkTables

end Uniform2754.LateProduct.Fast.Poly29
