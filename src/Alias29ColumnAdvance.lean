import Alias29ColumnRequests
namespace Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
variable (h : Hash) (c : Ctx) (b : Nat) (l r : Tr) (k i : Nat)

theorem value_if (us : List Node) (v : Node) (a b : VT) :
    Option.map VT.val (if us.contains v then none else some (VT.up v a b)) =
      if v ∈ us then none else some v := by
  by_cases e : v ∈ us
  · rw [if_pos (List.contains_iff_mem.mpr e),if_pos e]
    rfl
  · rw [if_neg (mt List.contains_iff_mem.mp e),if_neg e]
    rfl

def stateAt (s : Half) (z : List (Pair × Node)) := St.join z s.l s.r s.xs s.ys s.q
theorem advance_hit (n : Nat) (s : Half) (z : List (Pair × Node))
    {j : Pair} {t : Half} (ok : z.length < n) (yes : pick h c b l r k i s = some (j,t)) :
    (advance h c b l r k i n s z).2 = stateAt t (z ++ [(j,jv h c k i j)]) ∧
      (advance h c b l r k i n s z).1.map VT.val =
        if jv h c k i j ∈ z.map Prod.snd then none else some (jv h c k i j) := by
  unfold advance
  rw [nextM,if_pos ok,evalWithAnswerFn_bind]
  unfold pick found at yes
  cases f : evalWithAnswerFn h (fillM b (nextM c l (k-1) (2*i))
      (nextM c r (k-1) (2*i+1)) (l.cap+r.cap) s) with
  | mk ok t' =>
    rw [f] at yes
    cases ok <;> cases g : t'.q <;> simp only [g,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at yes
    rcases yes with ⟨rfl,rfl⟩
    simp only [g,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure]
    constructor
    · rfl
    · exact value_if _ _ _ _
#print axioms advance_hit
end
end Alias29.Images.FieldTree.Sr.Signer
