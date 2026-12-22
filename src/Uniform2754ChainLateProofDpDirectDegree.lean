import Uniform2754ChainLateProofDpDirectSupport

namespace Uniform2754.DirectKernel
open Finset Alias29.FastRows Alias29.PairLite

/-- A missing degree is harmless if every associated weight vanishes.
Pattern matching on the product here keeps it outside the split loop. -/
def combine (s m : ℕ) (weight : ℕ → ℕ) (v : Option ℕ) : Option ℕ :=
  match v with
  | none => if acc weight m == 0 then some 0 else none
  | some z => some (acc (fun e => weight e * slice s e z) m)

theorem combine_eq {s m : ℕ} {weight value : ℕ → ℕ} {v : Option ℕ}
    (h : ∀ e < m, ∀ z, v = some z → slice s e z = value e)
    {t : ℕ} (ok : combine s m weight v = some t) :
    (∑ e ∈ range m, weight e * value e) = t := by
  cases v with
  | none =>
    simp only [combine] at ok
    split at ok
    · rename_i hw
      rw [beq_iff_eq, seriesAcc] at hw
      rw [← Option.some.inj ok]
      apply sum_eq_zero
      intro e he
      have le : weight e ≤ ∑ j ∈ range m, weight j :=
        single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) he
      rw [Nat.eq_zero_of_le_zero (le.trans_eq hw), zero_mul]
    contradiction
  | some z =>
    simp only [combine, Option.some.injEq, seriesAcc] at ok
    rw [← ok]
    exact sum_congr rfl fun e he => by rw [h e (mem_range.mp he) z rfl]

/-- The diagonal tag weights can all be checked independently of the
lookup vectors. A zero row may skip the sparse lookup altogether. -/
def degree (s m n : ℕ) (f : Matrix) (x : ℕ → Option ℕ) (weight : ℕ → ℕ) :=
  if acc weight m == 0 then some 0 else combine s m weight (checked s m n f x)

theorem degree_eq {s m n : ℕ} {f : Matrix} {x : ℕ → Option ℕ} {v weight : ℕ → ℕ}
    (hn : 0 < n) (h : ∀ j t, x j = some t → v j = t)
    {t : ℕ} (ok : degree s m n f x weight = some t) :
    (∑ e ∈ range m, weight e * ∑ j ∈ range n, f e j * v j) = t := by
  unfold degree at ok
  split at ok
  · rename_i hz
    exact combine_eq (s := s) (v := none) (fun _ _ _ h => nomatch h)
      (by simp only [combine, hz, if_true]; exact ok)
  exact combine_eq (fun e he _ hz => checked_eq hn h hz e he) ok

#print axioms degree_eq
end Uniform2754.DirectKernel
