import Alias29ColumnFeeds
namespace Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open Alias29.Shortage.Warm
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
variable (h : Hash) (c : Ctx) (b n : Nat) (l r : Tr) (k i : Nat)

theorem reads (fuel : Nat) (s : Half) (z : List (Pair × Node))
    (budget : fuel + z.length = n) (can : Can h c k i (.join b n l r) (stateAt s z)) :
    Feeds (pull h c k i (.join b n l r))
      ((cut (shelf h c b n l r k i) (z.map Prod.fst).reverse (requests h c b l r k i fuel s)).map (jv h c k i))
      (z.map Prod.snd) (stateAt s z) := by
  induction fuel generalizing s z with
  | zero =>
    unfold requests
    rw [fetch,cut,List.map_nil,Feeds]
    exact advance_fail h c b l r k i n s z (.inl (by omega))
  | succ f ih =>
    unfold requests
    have small : z.length < n := by omega
    rw [fetch]
    cases e : pick h c b l r k i s with
    | none =>
      simp only [cut,List.map_nil,Feeds]
      exact advance_fail h c b l r k i n s z (.inr e)
    | some a =>
      obtain ⟨j,t⟩ := a
      obtain ⟨nextState,reply⟩ := advance_hit h c b l r k i n s z small e
      let x := jv h c k i j
      let nxt := pull h c k i (.join b n l r) (stateAt s z)
      change nxt.2 = stateAt t (z ++ [(j,x)]) at nextState
      change nxt.1.map VT.val = if x ∈ z.map Prod.snd then none else some x at reply
      have live (u : x ∉ z.map Prod.snd) : Can h c k i (.join b n l r) (stateAt t (z ++ [(j,x)])) := by
        rw [←nextState]
        apply canStep h c k i _ can
        intro eq
        rw [if_neg u, show nxt.1 = none from eq] at reply
        contradiction
      have covered (u : x ∉ z.map Prod.snd) :
          j ∈ shelf h c b n l r k i ∧ j ∉ (z.map Prod.fst).reverse := by
        refine ⟨(onShelf h c b n l r k i (live u) (j,x) (by simp)).1,?_⟩
        rw [List.mem_reverse]
        intro hj
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
        exact u (List.mem_map.mpr ⟨a,ha,(onShelf h c b n l r k i can a ha).2⟩)
      simp only [cut]
      split
      · rw [List.map_cons,Feeds]
        refine ⟨reply,fun u => ?_⟩
        change Feeds _ _ _ nxt.2
        rw [nextState]
        have step := ih t (z ++ [(j,x)]) (by simp; omega) (live u)
        simpa only [List.map_append,List.map_singleton,List.reverse_append,List.reverse_singleton,
          List.singleton_append,requests] using step
      next no =>
        rw [List.map_nil,Feeds]
        have twin := not_not.mp (mt covered no)
        rw [if_pos twin] at reply
        exact Option.map_eq_none_iff.mp reply
#print axioms reads
end
end Alias29.Images.FieldTree.Sr.Signer
