import Uniform2754ChainWarmProofTraceCore
namespace WarmCore

theorem bothRead {v off d q p n r s h : Nat}
    (pass : both v off d q p n r s h = true) {j : Nat} (hj : j<h) :
    (digit p j - digit n j) * 2^500 ≤ amount v (off+2*j) * d ∧
    (j ≠ q → (digit (r+n) j - digit (s+p) j) * 2^500 ≤ amount v (off+2*j+1) * (2*d)) := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [both,Bool.and_eq_true,Bool.and_eq_true] at pass
    by_cases c : j=h
    · subst j
      simp only [covers,decide_eq_true_eq,Nat.shiftLeft_eq,Bool.or_eq_true,beq_iff_eq] at pass
      exact ⟨pass.1.1,fun e => pass.1.2.resolve_left e⟩
    exact ih pass.2 (by omega)

theorem oneRead {v off d p n h : Nat} (pass : one v off d p n h = true)
    {j : Nat} (hj : j<h) :
    (digit p j - digit n j) * 2^500 ≤ amount v (off+j) * d := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [one,Bool.and_eq_true] at pass
    by_cases c : j=h
    · subst j
      simpa only [covers,decide_eq_true_eq,Nat.shiftLeft_eq] using pass.1
    exact ih pass.2 (by omega)

#print axioms bothRead
#print axioms oneRead
