import Uniform2754IncompleteD1RankExpand
namespace Uniform2754.SideEval.Wide.RankColumn
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Each field stores a 32-bit key above a 96-bit value. A miss falls back
to the original function, so validity imposes no ordering or coverage assumption. -/
def verify (f : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, x => Nat.beq (f (x/2^96)) (x%2^96)
  | d+1, n, x =>
    if n ≤ 1 then Nat.beq (f (x/2^96)) (x%2^96) else
      let k := n/2
      verify f d k (x%2^(128*k)) && verify f d (n-k) (x/2^(128*k))

def query (f : ℕ → ℕ) (key : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => if x/2^96 = key then x%2^96 else f key
  | d+1, n, x =>
    if n ≤ 1 then (if x/2^96 = key then x%2^96 else f key) else
      let k := n/2
      let top := x/2^(128*k)
      if key < top/2^96%2^32 then query f key d k (x%2^(128*k))
      else query f key d (n-k) top

theorem queryEq {f : ℕ → ℕ} {d n x : ℕ} (ok : verify f d n x = true) (key : ℕ) :
    query f key d n x = f key := by
  induction d generalizing n x with
  | zero =>
    rw [verify,Nat.beq_eq] at ok
    rw [query]
    split
    · subst key; exact ok.symm
    rfl
  | succ d ih =>
    rw [query]
    rw [verify] at ok
    split
    · rename_i h
      rw [if_pos h,Nat.beq_eq] at ok
      split
      · subst key; exact ok.symm
      rfl
    · rename_i h
      rw [if_neg h,Bool.and_eq_true] at ok
      dsimp only
      split
      · exact ih ok.1
      · exact ih ok.2

theorem verifyJoin {f : ℕ → ℕ} {d n x : ℕ} (h : 1 < n)
    (lo : verify f d (n/2) (x%2^(128*(n/2))) = true)
    (hi : verify f d (n-n/2) (x/2^(128*(n/2))) = true) :
    verify f (d+1) n x = true := by
  rw [verify,if_neg (Nat.not_le_of_lt h),Bool.and_eq_true]
  exact ⟨lo,hi⟩

#print axioms verifyJoin
#print axioms queryEq
end Uniform2754.SideEval.Wide.RankColumn
