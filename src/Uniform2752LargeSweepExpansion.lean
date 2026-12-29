import Uniform2752LargeSweepPermutation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

theorem power_perm (r z : ℚ) {xs ys : List ℚ} (p : xs.Perm ys) :
    chosen r (fun j => z^j) xs = chosen r (fun j => z^j) ys :=
  funext fun k => chosen_perm r z k (List.Perm.refl []) p

theorem ordinary_perm (r : ℚ) {xs ys : List ℚ} (p : xs.Perm ys) (z : ℚ) (k : ℕ) :
    ordinary r xs z k = ordinary r ys z k :=
  weighted_perm r (fun t => t^k) p z

variable {X : Type} [DecidableEq X]

def exactTerm (w : X → ℚ) (r : ℚ) (U : Finset X) :=
  chosen r (fun k => (0 : ℚ)^k) (U.toList.map w)

theorem exact_insert (w : X → ℚ) (r : ℚ) (x : X) (U : Finset X) (hx : x ∉ U) :
    exactTerm w r (insert x U) = incr r (w x) (exactTerm w r U) :=
  power_perm _ _ ((toList_insert hx).map w)

theorem exact_sum (w : X → ℚ) (r : ℚ) (S : Finset X) (k : ℕ) :
    ∑ U ∈ S.powerset, exactTerm w r U k = ordinary r (S.toList.map w) 0 k := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp [exactTerm,chosen,ordinary,weighted]
  | @insert x S hx ih =>
    rw [sum_powerset_insert hx,ih,ordinary_perm r ((toList_insert hx).map w)]
    have rest : ∑ U ∈ S.powerset, exactTerm w r (insert x U) k =
        incr r (w x) (ordinary r (S.toList.map w) 0) k := by
      trans ∑ U ∈ S.powerset, incr r (w x) (exactTerm w r U) k
      · refine sum_congr rfl fun U hU => ?_
        rw [exact_insert w r x U (fun h => hx (mem_powerset.mp hU h))]
      · simp only [incr,← ih,mul_sum]
        rw [sum_comm]
    rw [rest,incr_ordinary,List.map_cons]
    simp only [ordinary,weighted]
    ring

#print axioms exact_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
