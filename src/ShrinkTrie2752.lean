import Uniform2752FinalPProductCellCompact

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

def hit (t : PairBank) (d i : Nat) :=
  match t.nav d i with
  | .zero _ _ => true
  | _ => false

def audit (f : Nat → Nat × Nat) : Nat → Nat → Nat → PairBank → Bool
  | 0, lo, _, .zero a b => decide ((a,b) = f lo)
  | 0, _, _, .bit _ _ => false
  | _+1, _, _, .zero _ _ => false
  | d+1, lo, st, .bit l r =>
    audit f d lo (2*st) l && audit f d (lo+st) (2*st) r
  | _, _, _, .empty => true

theorem hit_value (f : Nat → Nat × Nat) (d lo st : Nat) (t : PairBank) (i : Nat)
    (ok : audit f d lo st t = true) (hi : i < 2^d) (h : hit t d i = true) :
    t.get i = f (lo+st*i) := by
  induction d generalizing lo st t i with
  | zero =>
    have : i = 0 := by omega
    subst i
    cases t with
    | empty => contradiction
    | bit => contradiction
    | zero a b => simpa [PairBank.get] using (of_decide_eq_true (p := (a,b) = f lo) ok)
  | succ d ih =>
    cases t with
    | empty => contradiction
    | zero => contradiction
    | bit l r =>
      rw [audit, Bool.and_eq_true] at ok
      rw [Nat.pow_succ] at hi
      unfold hit at h
      rw [PairBank.nav] at h
      rw [PairBank.get]
      by_cases hp : i % 2 = 0
      · rw [if_pos hp] at h ⊢
        rw [ih lo (2*st) l (i/2) ok.1 (by omega) h, Nat.mul_comm 2 st,
          Nat.mul_assoc, show 2*(i/2) = i by omega]
      · rw [if_neg hp] at h ⊢
        rw [ih (lo+st) (2*st) r (i/2) ok.2 (by omega) h, Nat.mul_comm 2 st,
          Nat.mul_assoc, Nat.add_assoc]
        congr 1
        rw [show st + st*(2*(i/2)) = st*i from by
          conv => lhs; lhs; rw [← Nat.mul_one st]
          rw [← Nat.mul_add, show 1+2*(i/2)=i by omega]]

#print axioms hit_value
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
