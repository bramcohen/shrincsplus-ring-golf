import Uniform2754LateProductFastCarry

namespace Uniform2754.LateProduct.Fast
open Finset Alias29.Radix
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

theorem read_div (x s : ℕ) : read x s = x / (2^768)^s % 2^768 := by
  rw [read, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

theorem up_le (x s : ℕ) : x ≤ up x s * 2^s := by
  have h := Nat.mod_add_div (x + (2^s-1)) (2^s)
  have z := Nat.mod_lt (x+(2^s-1)) (by positivity : 0 < 2^s)
  rw [up, Nat.shiftRight_eq_div_pow, mul_comm]
  omega

theorem entry_small (A X P : ℕ) (C : Bool → ℕ) (j e : ℕ) :
    entry A X P C j e ≤ 2^400 := by
  have h (x s : ℕ) : up (read x s) 368 ≤ 2^400 := by
    have lo : read x s < 2^768 := by
      rw [read_div]
      exact Nat.mod_lt _ (by positivity)
    rw [up, Nat.shiftRight_eq_div_pow]
    omega
  exact h _ _

private theorem triangle (w : ℕ) (hw : w ≤ 29) (f : ℕ → ℕ → ℕ)
    (hf : ∀ d e, f d e ≤ 2^400) (e l : ℕ) (h : e+l < w) :
    read (Raw.digits (fun d => Raw.digits (fun a =>
      f d a <<< (768*(a+w*(d-a)))) (d+1)) w) (e+w*l) = f (e+l) e := by
  let wt := fun p : Fin w × Fin w =>
    if p.2.val ≤ p.1.val then f p.1.val p.2.val else 0
  let pos := fun p : Fin w × Fin w => p.2.val+w*(p.1.val-p.2.val)
  have bound : (∑ p, wt p) < 2^768 := by
    calc
      _ ≤ ∑ _p : Fin w × Fin w, (2:ℕ)^400 := by
        apply sum_le_sum
        intro p _
        unfold wt
        split
        · exact hf _ _
        · exact Nat.zero_le _
      _ = w*w*2^400 := by simp
      _ ≤ 29*29*2^400 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hw hw)
      _ < _ := by decide
  have room (a b : ℕ) (ha : a<w) (hb : b<w) : a+w*b < w*w := calc
    _ < w+w*b := Nat.add_lt_add_right ha _
    _ = w*(b+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left w hb
  have full : Raw.digits (fun d => Raw.digits (fun a =>
      f d a <<< (768*(a+w*(d-a)))) (d+1)) w = pack (2^768) wt pos := by
    rw [sum_digits, ← Fin.sum_univ_eq_sum_range, pack, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro d _
    rw [sum_digits]
    let g := fun a => (if a ≤ d.val then f d.val a else 0) * (2^768)^(a+w*(d.val-a))
    change _ = ∑ a : Fin w, g a.val
    rw [Fin.sum_univ_eq_sum_range]
    refine Eq.trans (b := ∑ a ∈ range (d.val+1), g a) ?_ ?_
    · refine sum_congr rfl fun a ha => ?_
      simp only [g, if_pos (Nat.le_of_lt_succ (mem_range.mp ha)), Nat.shiftLeft_eq, pow_mul]
    · apply sum_subset (range_mono d.isLt)
      intro a _ ha
      simp [g, show ¬ a ≤ d.val by simp only [mem_range] at ha; omega]
  rw [full, read_eq, recover _ wt pos (w*w) (fun p =>
    room _ _ p.2.isLt (by have := p.1.isLt; omega)) bound _ (room e l (by omega) (by omega))]
  let p : Fin w × Fin w := (⟨e+l,h⟩, ⟨e,by omega⟩)
  rw [atDegree, sum_eq_single p]
  · simp [wt, p]
  · intro q hq ne
    have eq : q.2.val+w*(q.1.val-q.2.val) = e+w*l := (mem_filter.mp hq).2
    unfold wt
    split
    · have r := congrArg (· % w) eq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt q.2.isLt, Nat.mod_eq_of_lt (by omega : e<w)] at r
      have s := congrArg (· / w) eq
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt q.2.isLt, Nat.div_eq_of_lt (by omega : e<w)] at s
      exact (ne (Prod.ext (Fin.ext (by simp only [p]; omega)) (Fin.ext r))).elim
    · rfl
  · simp [p, pos]

private theorem up_room {x s : ℕ} (h : x ≤ 2^336 * 2^s) : up x s ≤ 2^336 := by
  rw [up, Nat.shiftRight_eq_div_pow, ← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul (by positivity), Nat.succ_mul]
  have : 0 < (2:ℕ)^s := by positivity
  omega

theorem safe_fits {X P n j : ℕ} {C : Bool → ℕ}
    (h : safe X P C n = true) (hj : j ≤ n) (hn : n ≤ 28) : fits X P C j = true := by
  simp only [safe, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hx,hp⟩,hc⟩ := h
  simp only [fits, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro r hr
  let a := j-r/4
  have ha : a ≤ 28 := by unfold a; omega
  have hi := hc (r/4) (by omega)
  have z : read (C (decide (r%4 ≥ 2))) (r/4) ≤ 2^242 := by
    cases decide (r%4 ≥ 2) <;> tauto
  have w := Nat.mul_le_mul_right (2^64) (Nat.mul_le_mul z (Nat.pow_le_pow_left hx a))
  simp only [lane, Nat.shiftLeft_eq]
  split
  · apply up_room
    apply w.trans
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a at *; omega)
  · apply up_room
    apply (Nat.mul_le_mul w hp).trans
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a at *; omega)

theorem run_get {A : Bank} {n u b k X P W : ℕ} {i : Bool} {C : Bool → ℕ}
    (hn : n ≤ 28) (ok : run A n u b k i X P C = some W) (e l : ℕ) (h : k+e+l ≤ n) :
    fits X P C (k+(e+l)) = true ∧
    read W (e+(n-k+1)*l) = entry (A u b k (e+l) i) X P C (k+(e+l)) e := by
  simp only [run] at ok
  split at ok
  · rename_i fit
    refine ⟨safe_fits fit (by omega) hn, ?_⟩
    rw [← Option.some.inj ok]
    exact triangle (n-k+1) (by omega)
      (fun d a => entry (A u b k d i) X P C (k+d) a)
      (fun _ _ => entry_small ..) e l (by omega)
  · contradiction

#print axioms run_get
end Uniform2754.LateProduct.Fast
