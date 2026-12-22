import Uniform2754LightPassBill
import Uniform2754LightPriceActive
import Uniform2754LightSplitDomain

/-! UNTESTED. A `splitPass` with all read counts zero is zero: the counts are required to vanish only for `n <= q-k-x` and `e <= n` when `k+x <= q`
(and at `n = 0` otherwise), through the active split interface, so no other data is read. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightBillFold

/-- UNTESTED. No nonzero count below `m` gives the empty active list. -/
theorem activeSplits_nil_of_zero (T : Nat → Nat) (m : Nat) (h : ∀ e, e < m → T e = 0) : activeSplits T m = [] := by
  cases hl : activeSplits T m with
  | nil => rfl
  | cons hd tl =>
    obtain ⟨j, v⟩ := hd
    have hm : (j, v) ∈ activeSplits T m := by rw [hl]; exact List.mem_cons_self ..
    obtain ⟨h1, h2, _⟩ := (mem_activeSplits T m j v).1 hm
    exact absurd (h j h1) h2

/-- UNTESTED. Zero counts on the entries give a zero `splitPrice`. -/
theorem splitPrice_zero (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat) (K : Nat → Nat → Nat → Nat) (a c : Nat)
    (h : ∀ e, e < n+1 → T e = 0) : splitPrice q k x n y p T K a c = 0 := by
  have := splitPrice_le_nil q k x n y p T K a c 0 (activeSplits_nil_of_zero T (n+1) h)
  exact Nat.le_zero.1 this

/-- UNTESTED. A weighted sum of zero ceilings is zero. -/
theorem sumTo_mul_zero (w : Nat → Nat) (m : Nat) : sumTo (fun n => w n * 0) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo_succ, ih]; simp

/-- UNTESTED. A `splitPass` whose read counts all vanish is zero. -/
theorem splitPass_zero (D R q k x y a c : Nat) (p T : Nat → Nat → Nat) (K : Lanes)
    (h : k+x ≤ q → ∀ n, n < q-k-x+1 → ∀ e, e < n+1 → T n e = 0) (h0 : ¬ k+x ≤ q → T 0 0 = 0) :
    splitPass D R q k x y a c p T K = 0 := by
  apply Nat.le_zero.1
  apply splitPass_le_cap D R q k x y a c p T K (fun _ => 0) 0
  · intro n hn
    by_cases hs : k+x ≤ q
    · exact Nat.le_of_eq (splitPrice_zero _ _ _ _ _ _ _ _ _ _ (h hs n hn))
    · have hn0 : n = 0 := by omega
      subst hn0
      exact Nat.le_of_eq (splitPrice_zero _ _ _ _ _ _ _ _ _ _
        (fun e he => by
          have he0 : e = 0 := by omega
          subst he0
          exact h0 hs))
  · intro hs
    rw [sumTo_mul_zero (fun n => D^(q-n) * R^(q-(k+n))) (q-k-x+1)]
    exact Nat.le_refl _
  · intro hs
    exact Nat.le_of_eq (by rw [Nat.mul_zero])

#print axioms activeSplits_nil_of_zero
#print axioms splitPass_zero
end Uniform2754.LightPriceDigits
