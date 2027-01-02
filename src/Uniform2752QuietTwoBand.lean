import Mathlib.Tactic.Ring
import Uniform2752QuietLinear
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Uniform2752QuietUnroll

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false

set_option maxHeartbeats 400000

theorem cnt_eq_zero (b L k S r : ℕ) (h1 : 2049 * k + 1 ≤ b + S) (h2 : b + L ≤ 2049 * k + S)
    (hS : S ≤ 1024) (hr : r = 1024 ∨ r = 1025) : cnt b L r = 0 := by
  unfold cnt
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [mem_band] at hx
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
  omega

theorem Ui_cnt_near (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) :
    ∀ (b L k R : ℕ), 1 ≤ b → 2049 * k ≤ b + R → b + L ≤ 2049 * k + R + 1 →
      ∃ b' k' : ℕ, 1 ≤ b' ∧ Agree (Ui cs (cnt b L)) (cnt b' (2 ^ cs.length * L)) ∧
        2049 * k' + 1 ≤ b' + (R + 1) * 2 ^ cs.length ∧
        b' + 2 ^ cs.length * L ≤ 2049 * k' + (R + 1) * 2 ^ cs.length := by
  induction cs with
  | nil =>
    intro b L k R hb h1 h2
    refine ⟨b, k, hb, ?_, ?_, ?_⟩
    · intro r _
      simp [Ui]
    · simp only [List.length_nil, pow_zero, Nat.mul_one, Nat.one_mul]
      omega
    · simp only [List.length_nil, pow_zero, Nat.mul_one, Nat.one_mul]
      omega
  | cons c cs ih =>
    intro b L k R hb h1 h2
    have hc : c ≤ 1 := hcs c (List.mem_cons_self ..)
    obtain ⟨b', k', hb', e, g1, g2⟩ := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      (2 * b - c) (2 * L) (2 * k) (2 * R + 1) (by omega) (by omega) (by omega)
    have e1 : (2 * R + 1 + 1) * 2 ^ cs.length = (R + 1) * 2 ^ (cs.length + 1) := by ring
    have e2 : 2 ^ cs.length * (2 * L) = 2 ^ (cs.length + 1) * L := by ring
    have hag := (Ui_agree cs (U_cnt c b L hc hb)).trans e
    rw [e2] at hag
    rw [e1] at g1 g2
    rw [e2] at g2
    simp only [List.length_cons]
    exact ⟨b', k', hb', hag, g1, g2⟩

theorem Ui_cnt_zero_at (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L k R : ℕ) (hb : 1 ≤ b)
    (h1 : 2049 * k ≤ b + R) (h2 : b + L ≤ 2049 * k + R + 1)
    (hbig : (R + 1) * 2 ^ cs.length ≤ 1024) (r : ℕ) (hr : r = 1024 ∨ r = 1025) :
    Ui cs (cnt b L) r = 0 := by
  obtain ⟨b', k', hb', e, g1, g2⟩ := Ui_cnt_near cs hcs b L k R hb h1 h2
  have hr2 : r < 2049 := by omega
  rw [e r hr2]
  exact cnt_eq_zero b' _ k' _ r g1 g2 hbig hr

theorem Dsol_apply (bits : ℕ → ℕ) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) (n r : ℕ) :
    Dsol bits I D0 n r =
      Ui (seg bits 0 n) D0 r + ∑ i ∈ range n, Ui (seg bits (i + 1) (n - 1 - i)) (I i) r := by
  have h := congrFun (Dsol_unroll bits I D0 n) r
  exact h

theorem Dsol_between (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (k0 K0 b0 L0 : ℕ) (hb0 : 1 ≤ b0)
    (h0lo : Le (vsmul k0 (cnt b0 L0)) D0) (h0hi : Le D0 (vsmul K0 (cnt b0 L0)))
    (fl cp bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hlo : ∀ i, Le (vsmul (fl i) (cnt (bb i) 3)) (I i))
    (hhi : ∀ i, Le (I i) (vsmul (cp i) (cnt (bb i) 3))) (n r : ℕ) (hr : r < 2049) :
    k0 * (2 ^ n * L0 / 2049) + ∑ i ∈ range n, fl i * (2 ^ (n - 1 - i) * 3 / 2049) ≤
        Dsol bits I D0 n r ∧
      Dsol bits I D0 n r ≤
        K0 * ceiling (2 ^ n * L0) + ∑ i ∈ range n, cp i * ceiling (2 ^ (n - 1 - i) * 3) := by
  rw [Dsol_apply]
  have hseg0 := Ui_between (seg bits 0 n) (seg_le bits hbits 0 n) b0 L0 k0 K0 D0 h0lo h0hi hb0 r hr
  rw [seg_length] at hseg0
  have hterm : ∀ i : ℕ, i ∈ range n →
      fl i * (2 ^ (n - 1 - i) * 3 / 2049) ≤ Ui (seg bits (i + 1) (n - 1 - i)) (I i) r ∧
        Ui (seg bits (i + 1) (n - 1 - i)) (I i) r ≤ cp i * ceiling (2 ^ (n - 1 - i) * 3) := by
    intro i _
    have h := Ui_between (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
      (bb i) 3 (fl i) (cp i) (I i) (hlo i) (hhi i) (hbb i) r hr
    rw [seg_length] at h
    exact h
  constructor
  · exact Nat.add_le_add hseg0.1 (Finset.sum_le_sum (fun i hi => (hterm i hi).1))
  · exact Nat.add_le_add hseg0.2 (Finset.sum_le_sum (fun i hi => (hterm i hi).2))

theorem Ui_le_ceiling (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L K : ℕ) (v : ℕ → ℕ)
    (hv : Le v (vsmul K (cnt b L))) (hb : 1 ≤ b) (r : ℕ) (hr : r < 2049) :
    Ui cs v r ≤ K * ceiling (2 ^ cs.length * L) := by
  have h1 := Ui_le cs hv r hr
  rw [Ui_smul] at h1
  have h2 := (Ui_cnt_bounds cs hcs b L r hb hr).2
  exact le_trans h1 (Nat.mul_le_mul_left K h2)

theorem Ui_le_zero (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L K k R : ℕ) (v : ℕ → ℕ)
    (hv : Le v (vsmul K (cnt b L))) (hb : 1 ≤ b) (h1 : 2049 * k ≤ b + R)
    (h2 : b + L ≤ 2049 * k + R + 1) (hbig : (R + 1) * 2 ^ cs.length ≤ 1024) (r : ℕ)
    (hr : r = 1024 ∨ r = 1025) : Ui cs v r = 0 := by
  have hr2 : r < 2049 := by omega
  have h3 := Ui_le cs hv r hr2
  rw [Ui_smul] at h3
  have h4 := Ui_cnt_zero_at cs hcs b L k R hb h1 h2 hbig r hr
  have h5 : vsmul K (Ui cs (cnt b L)) r = 0 := by
    unfold vsmul
    rw [h4, Nat.mul_zero]
  omega

theorem Dsol_upper_zero (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (K0 b0 L0 k0 R0 : ℕ) (hb0 : 1 ≤ b0) (h0hi : Le D0 (vsmul K0 (cnt b0 L0)))
    (h01 : 2049 * k0 ≤ b0 + R0) (h02 : b0 + L0 ≤ 2049 * k0 + R0 + 1)
    (cp bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hnear : ∀ i, ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (hhi : ∀ i, Le (I i) (vsmul (cp i) (cnt (bb i) 3))) (n r : ℕ) (hr : r = 1024 ∨ r = 1025) :
    Dsol bits I D0 n r ≤
      (if (R0 + 1) * 2 ^ n ≤ 1024 then 0 else K0 * ceiling (2 ^ n * L0)) +
        ∑ i ∈ range n, (if 3 * 2 ^ (n - 1 - i) ≤ 1024 then 0
          else cp i * ceiling (2 ^ (n - 1 - i) * 3)) := by
  have hr2 : r < 2049 := by omega
  rw [Dsol_apply]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum (fun i _ => ?_))
  · by_cases h : (R0 + 1) * 2 ^ n ≤ 1024
    · rw [if_pos h]
      have := Ui_le_zero (seg bits 0 n) (seg_le bits hbits 0 n) b0 L0 K0 k0 R0 D0 h0hi hb0 h01 h02
        (by rw [seg_length]; exact h) r hr
      omega
    · rw [if_neg h]
      have := Ui_le_ceiling (seg bits 0 n) (seg_le bits hbits 0 n) b0 L0 K0 D0 h0hi hb0 r hr2
      rw [seg_length] at this
      exact this
  · by_cases h : 3 * 2 ^ (n - 1 - i) ≤ 1024
    · rw [if_pos h]
      obtain ⟨k, hk1, hk2⟩ := hnear i
      have := Ui_le_zero (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) k 2 (I i) (hhi i) (hbb i) hk1 (by omega)
        (by rw [seg_length]; exact h) r hr
      omega
    · rw [if_neg h]
      have := Ui_le_ceiling (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) (I i) (hhi i) (hbb i) r hr2
      rw [seg_length] at this
      exact this

theorem Ui_ge_floor (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L k : ℕ) (v : ℕ → ℕ)
    (hv : Le (vsmul k (cnt b L)) v) (hb : 1 ≤ b) (r : ℕ) (hr : r < 2049) :
    k * (2 ^ cs.length * L / 2049) ≤ Ui cs v r := by
  have h1 := Ui_le cs hv r hr
  rw [Ui_smul] at h1
  have h2 := (Ui_cnt_bounds cs hcs b L r hb hr).1
  exact le_trans (Nat.mul_le_mul_left k h2) h1

theorem Dsol_two_lower (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (b0 L0 b1 L1 : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0lo : Le (vadd (cnt b0 L0) (cnt b1 L1)) D0)
    (fl bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hlo : ∀ i, Le (vsmul (fl i) (cnt (bb i) 3)) (I i)) (n r : ℕ) (hr : r < 2049) :
    2 ^ n * L0 / 2049 + 2 ^ n * L1 / 2049 + ∑ i ∈ range n, fl i * (2 ^ (n - 1 - i) * 3 / 2049) ≤
      Dsol bits I D0 n r := by
  rw [Dsol_apply]
  have hcs := seg_le bits hbits 0 n
  have h := Ui_le (seg bits 0 n) h0lo r hr
  rw [Ui_add] at h
  have e0 := (Ui_cnt_bounds (seg bits 0 n) hcs b0 L0 r hb0 hr).1
  have e1 := (Ui_cnt_bounds (seg bits 0 n) hcs b1 L1 r hb1 hr).1
  rw [seg_length] at e0 e1
  have hsum : ∑ i ∈ range n, fl i * (2 ^ (n - 1 - i) * 3 / 2049) ≤
      ∑ i ∈ range n, Ui (seg bits (i + 1) (n - 1 - i)) (I i) r := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := Ui_ge_floor (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
      (bb i) 3 (fl i) (I i) (hlo i) (hbb i) r hr
    rw [seg_length] at this
    exact this
  have h' : Ui (seg bits 0 n) (cnt b0 L0) r + Ui (seg bits 0 n) (cnt b1 L1) r ≤
      Ui (seg bits 0 n) D0 r := h
  omega

theorem Dsol_two_upper (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (b0 L0 b1 L1 k0 R0 : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0hi : Le D0 (vadd (cnt b0 L0) (cnt b1 L1)))
    (h01 : 2049 * k0 ≤ b0 + R0) (h02 : b0 + L0 ≤ 2049 * k0 + R0 + 1)
    (cp bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hnear : ∀ i, ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (hhi : ∀ i, Le (I i) (vsmul (cp i) (cnt (bb i) 3))) (n r : ℕ) (hr : r = 1024 ∨ r = 1025) :
    Dsol bits I D0 n r ≤
      (if (R0 + 1) * 2 ^ n ≤ 1024 then 0 else ceiling (2 ^ n * L0)) + ceiling (2 ^ n * L1) +
        ∑ i ∈ range n, (if 3 * 2 ^ (n - 1 - i) ≤ 1024 then 0
          else cp i * ceiling (2 ^ (n - 1 - i) * 3)) := by
  have hr2 : r < 2049 := by omega
  rw [Dsol_apply]
  have hcs := seg_le bits hbits 0 n
  have h := Ui_le (seg bits 0 n) h0hi r hr2
  rw [Ui_add] at h
  have h' : Ui (seg bits 0 n) D0 r ≤
      Ui (seg bits 0 n) (cnt b0 L0) r + Ui (seg bits 0 n) (cnt b1 L1) r := h
  have e1 := (Ui_cnt_bounds (seg bits 0 n) hcs b1 L1 r hb1 hr2).2
  rw [seg_length] at e1
  have e0 : Ui (seg bits 0 n) (cnt b0 L0) r ≤
      (if (R0 + 1) * 2 ^ n ≤ 1024 then 0 else ceiling (2 ^ n * L0)) := by
    by_cases hh : (R0 + 1) * 2 ^ n ≤ 1024
    · rw [if_pos hh]
      have := Ui_cnt_zero_at (seg bits 0 n) hcs b0 L0 k0 R0 hb0 h01 h02
        (by rw [seg_length]; exact hh) r hr
      omega
    · rw [if_neg hh]
      have := (Ui_cnt_bounds (seg bits 0 n) hcs b0 L0 r hb0 hr2).2
      rw [seg_length] at this
      exact this
  have hsum : ∑ i ∈ range n, Ui (seg bits (i + 1) (n - 1 - i)) (I i) r ≤
      ∑ i ∈ range n, (if 3 * 2 ^ (n - 1 - i) ≤ 1024 then 0
        else cp i * ceiling (2 ^ (n - 1 - i) * 3)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases hh : 3 * 2 ^ (n - 1 - i) ≤ 1024
    · rw [if_pos hh]
      obtain ⟨k, hk1, hk2⟩ := hnear i
      have := Ui_le_zero (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) k 2 (I i) (hhi i) (hbb i) hk1 (by omega)
        (by rw [seg_length]; exact hh) r hr
      omega
    · rw [if_neg hh]
      have := Ui_le_ceiling (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) (I i) (hhi i) (hbb i) r hr2
      rw [seg_length] at this
      exact this
  omega

end Short2755.Primary.RootGame.Alias29.Reentry
