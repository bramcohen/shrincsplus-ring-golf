import ShrinkTrie2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem audit_join (f : Nat → Nat × Nat) (d k : Nat) (t : PairBank) (lo st : Nat)
    (hc : t.canonTop k = true)
    (h : ∀ i < 2^k, audit f d (lo+st*i) (st*2^k) (t.nav k i) = true) :
    audit f (d+k) lo st t = true := by
  induction k generalizing t lo st with
  | zero =>
    simpa [PairBank.nav] using h 0 (by decide)
  | succ k ih =>
    cases t with
    | empty => rfl
    | zero => contradiction
    | bit l r =>
      simp only [PairBank.canonTop, Bool.and_eq_true] at hc
      rw [← Nat.add_assoc,audit,Bool.and_eq_true]
      rw [Nat.pow_succ] at h
      have stEq : st*(2^k*2) = 2*st*2^k := by
        rw [← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc]
      constructor
      · refine ih l lo (2*st) hc.1.2 (fun i hi => ?_)
        have a := h (2*i) (by omega)
        rw [PairBank.nav,if_pos (by omega),show 2*i/2=i by omega,stEq,
          ← Nat.mul_assoc st 2 i,Nat.mul_comm st 2] at a
        exact a
      · refine ih r (lo+st) (2*st) hc.2 (fun i hi => ?_)
        have a := h (2*i+1) (by omega)
        rw [PairBank.nav,if_neg (by omega),show (2*i+1)/2=i by omega,stEq,
          Nat.mul_add,Nat.mul_one,← Nat.mul_assoc st 2 i,Nat.mul_comm st 2,
          Nat.add_comm _ st,← Nat.add_assoc] at a
        exact a

#print axioms audit_join
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
