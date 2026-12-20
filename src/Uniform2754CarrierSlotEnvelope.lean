import Uniform2754CarrierSlotPaid
import Uniform2754IncompleteKronecker

/-! An envelope compares a list of weighted choices against natural
polynomial coefficients. Prefixing shifts degrees and multiplies fees. -/
namespace Uniform2754.CarrierSlot
open Finset Polynomial
noncomputable section

structure Readout (α : Type) where
  degree : α → ℕ
  weight : α → ℚ

variable {α β : Type} {v : Readout α} {u : Readout β} {P Q : ℕ[X]} {xs ys : List α}

def digit (v : Readout α) (n : ℕ) (x : α) := if v.degree x = n then v.weight x else 0

def Envelope (v : Readout α) (xs : List α) (P : ℕ[X]) :=
  ∀ n, (xs.map (digit v n)).sum ≤ (P.coeff n : ℚ)

theorem empty (v : Readout α) (P : ℕ[X]) : Envelope v [] P := by
  intro n
  simp

theorem single {x : α} {a : ℕ} (h : v.weight x ≤ (a : ℚ)) :
    Envelope v [x] (C a * X ^ v.degree x) := by
  intro n
  rw [coeff_C_mul,coeff_X_pow]
  by_cases e : v.degree x = n
  · simp [digit,e,h]
  · simp [digit,e,Ne.symm e]

theorem Envelope.append (a : Envelope v xs P) (b : Envelope v ys Q) :
    Envelope v (xs++ys) (P+Q) := by
  intro n
  rw [List.map_append,List.sum_append,coeff_add,Nat.cast_add]
  exact add_le_add (a n) (b n)

theorem ranges {f : ℕ → List α} {g : ℕ → ℕ[X]} (m : ℕ)
    (h : ∀ k < m, Envelope v (f k) (g k)) :
    Envelope v ((List.range m).flatMap f) (∑ k ∈ range m, g k) := by
  intro n
  rw [flat_sum _ _ _ (fun k => ((f k).map (digit v n)).sum) (fun _ => rfl),
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,finsetSum_coeff,Nat.cast_sum]
  exact sum_le_sum fun k hk => h k (mem_range.mp hk) n

theorem Envelope.prefix (env : Envelope v xs P) (f : α → β) (k a : ℕ)
    (deg : ∀ x ∈ xs, u.degree (f x) = k + v.degree x)
    (pay : ∀ x ∈ xs, u.weight (f x) ≤ (a : ℚ) * v.weight x) :
    Envelope u (xs.map f) (C a * X ^ k * P) := by
  intro n
  rw [List.map_map,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases le : k ≤ n
  · rw [if_pos le,Nat.cast_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (env (n-k)) (Nat.cast_nonneg a))
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro x hx
    simp only [Function.comp_apply,digit,deg x hx]
    by_cases e : v.degree x = n-k
    · rw [if_pos (by omega),if_pos e]
      exact pay x hx
    · simp [e,show k + v.degree x ≠ n by omega]
  · rw [if_neg le,mul_zero,Nat.cast_zero]
    apply le_of_eq
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    simp [digit,deg x hx,show k + v.degree x ≠ n by omega]

#print axioms Envelope.prefix
#print axioms ranges
end
end Uniform2754.CarrierSlot
