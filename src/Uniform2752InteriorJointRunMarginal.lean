import Uniform2752InteriorJointRankAtoms

/-! JointRunMarginal2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
set_option exponentiation.threshold 512
open Short2755.Primary.RootGame.Alias29.Paths
noncomputable section
def turnCount (r i : Nat) :=
  ((List.finRange 16).map fun u => if (live r u 4).toNat = i then 1 else 0).sum

private theorem turnCases : ∀ r : Fin 5,
    turnCount r.val 0 = 16-2^r.val ∧ turnCount r.val 1 = 2^r.val := by
  decide +kernel

private theorem turns (b : Nat) (a : Fin (radix b)) (r i : Nat)
    (l : List (Fin (radix b))) :
    mass (counts i (l.flatMap (fun y => (List.finRange 16).map (rankAtom b a y r)))) 0 0 =
      turnCount r i * l.length := by
  induction l with
  | nil => simp [mass,counts]
  | cons y l ih =>
    have e (xs ys : List Atom) :
        mass (counts i (xs ++ ys)) 0 0 = mass (counts i xs) 0 0 + mass (counts i ys) 0 0 :=
      by simp [mass,counts]
    rw [List.flatMap_cons,e,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    simp [mass,counts,rankAtom,hit,turnCount,Function.comp_def] <;> rfl

theorem runMarginal (b : Nat) (a : Fin (radix b)) (r : Nat) (h : r ≤ 4) :
    pairAt (rankToken b a r) 0 =
      ((16-2^r)*radix b,2^r*radix b) := by
  have e : turnCount r 0 = 16-2^r ∧ turnCount r 1 = 2^r := turnCases ⟨r,by omega⟩
  simp only [pairAt,rankToken,turns,List.length_finRange,e.1,e.2]
#print axioms runMarginal
end
end Uniform2752InteriorBandCore.Exact
