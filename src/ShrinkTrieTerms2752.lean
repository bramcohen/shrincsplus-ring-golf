import ShrinkTrie2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainCompact

def addr (capN j : Nat) (s : Mix.State) (tm : RawTerm) : Nat :=
  contractIdx capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1

theorem terms_eq (f : Nat → Nat × Nat) (q capN shiftMask3 j : Nat)
    (bank : PairBank) (s : Mix.State) (tms : List RawTerm)
    (ha : audit f (contractDepth capN j) 0 1 bank = true)
    (ok : tms.all (checkTermFastOk q capN shiftMask3 j s) = true)
    (hits : tms.all (fun tm => hit bank (contractDepth capN j) (addr capN j s tm)) = true) :
    termsAccFast capN j bank s tms =
      termsAccFast capN j (PairBank.build f (contractDepth capN j) 0 1) s tms := by
  induction tms with
  | nil => rfl
  | cons tm rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok hits
    have v := ok.1
    simp only [checkTermFastOk, Bool.and_eq_true, decide_eq_true_eq] at v
    have e := hit_value f _ 0 1 bank (addr capN j s tm) ha v.2 hits.1
    simp only [addr, Nat.zero_add, Nat.one_mul] at e
    simp only [termsAccFast, canonNat_eq, ih ok.2 hits.2]
    rw [PairBank.build_get _ _ 0 1 _ v.2, Nat.zero_add, Nat.mul_one, e]

#print axioms terms_eq
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
