import Mathlib.Algebra.BigOperators.Fin
import Alias29HeaderPay
namespace Alias29.Header
open Finset
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit
set_option maxHeartbeats 500000

def lateFee (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) (i : Fin q) :=
  (if i ∈ pay t 10 (keys10 s) then 2*w 6 else 0) +
    ∑ k ∈ range 5, w (7+k) * (points s (6+(k+1)) (e.u i (11+(k+1)))).card

def lateCap (w : ℕ → ℕ) (b : ℕ) :=
  ∑ k ∈ range 5, w (7+k) * min b (2^(k+1))

def fee (w : ℕ → ℕ) (t : Tracks s) (n : ℕ) (i : Fin q) :=
  (if n ≠ 0 ∧ i ∈ pay t (5+n) (inside (pool s n)) then 2*w (n+1) else 0) +
  (if i ∈ pay t (5+n) (fringe (pool s n)) then w (n+1) else 0)

def shared (w : ℕ → ℕ) (s : Stream q) :=
  2*w 1 * (marked s 5 (inside (alive s 5))).card

theorem late_bound_one (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) (i : Fin q) :
    lateFee w t e i ≤ (if i ∈ pay t 10 (keys10 s) then 2*w 6 else 0) +
      lateCap w (alive s 5).card := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro k hk
  have h := mem_range.mp hk
  apply Nat.mul_le_mul_left
  exact le_min (point_bound s (by omega) _) (overall_bound s (k+1) _)

private theorem total (m : ℕ) (F : Finset (Fin q)) :
    (∑ i, if i ∈ F then m else 0) = m * F.card := by
  rw [sum_ite_mem univ F (fun _ => m), univ_inter, sum_const, smul_eq_mul,Nat.mul_comm]

theorem late_sum (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) :
    w 6 * (lost s 10).card +
      (∑ k ∈ range 5, w (7+k) * (lost s (10+(k+1))).card) ≤ ∑ i, lateFee w t e i := by
  unfold lateFee
  rw [sum_add_distrib, total,sum_comm (s:=univ) (t:=range 5)]
  apply Nat.add_le_add
  · rw [Nat.mul_comm 2 _, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (at10 t)
  · apply sum_le_sum
    intro k _
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (emitted e (by omega))

theorem early_one (w : ℕ → ℕ) (t : Tracks s) {n : ℕ} (hn : n < 5) :
    w (n+1) * (lost s (5+n)).card ≤
      (if n = 0 then shared w s else 0) + ∑ i, fee w t n i := by
  have h := marked_bound s (5+n) (pool s n) (covers s 5 n) (by omega)
  have h1 := pay_card (s:=s) (L:=inside (pool s n)) (n:=n) t (by omega)
    (fun _ m => mem_union.mpr (.inl (mem_inter.mp m).1))
  have h2 := pay_card (s:=s) (L:=fringe (pool s n)) (n:=n) t (by omega) (by
    intro i m
    rcases mem_union.mp m with h|h
    · exact mem_union.mpr (.inl (run_mem.mp h).1)
    · exact mem_union.mpr (.inr (mem_sdiff.mp h).1))
  refine (Nat.mul_le_mul_left _ h).trans ?_
  unfold fee
  rw [Nat.mul_add,sum_add_distrib,total,← Nat.add_assoc,← Nat.mul_assoc,Nat.mul_comm _ 2]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ h2)
  by_cases hn0 : n = 0
  · subst n
    simp [shared,pool,expandAt]
  · simp only [hn0, ne_eq,not_false_eq_true,true_and,if_false,zero_add,total]
    exact Nat.mul_le_mul_left _ h1

theorem combined {m : ℕ} (d : Dual m) (t : Tracks s) (e : Emissions s) (hq : q ≤ m) :
    d.w 0 * (alive s 5).card ≤ shared d.w s +
      ∑ i, ((∑ n ∈ range 5, fee d.w t n i) + lateFee d.w t e i) := by
  refine (necessary d s hq).trans ?_
  have h := sum_le_sum (s:=range 5) (fun n h => early_one d.w t (mem_range.mp h))
  rw [sum_add_distrib, sum_ite_eq' _ 0,if_pos (mem_range.mpr (show 0 < 5 by decide))] at h
  rw [sum_range_add (n:=5) (m:=6), sum_range_succ' (n:=5), sum_add_distrib (s:=univ),
    sum_comm (s:=univ) (t:=range 5),← Nat.add_assoc (shared d.w s)]
  apply Nat.add_le_add h
  refine le_trans ?_ (late_sum d.w t e)
  rw [Nat.add_comm]
  apply Nat.add_le_add (le_refl _)
  apply sum_le_sum
  intro k _
  rw [show 5+(k+1)+1=7+k by omega, show 5+(5+(k+1))=10+(k+1) by omega]
end Alias29.Header
