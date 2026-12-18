import Alias29ColumnPending
namespace Alias29.Shortage.Replay
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable (h : Hash) (nl nr : NextOne) (n : Nat) (l r : St) (a b : List VT)

theorem pushL (e : a.length = b.length) :
    active h nl nr (n+1) ⟨l,r,a,b,[]⟩ =
      match evalWithAnswerFn h (nl l) with
      | (none,_) => none
      | (some v,l') => active h nl nr n ⟨l',r,(a ++ [v]),b,pairs 19 [v] b⟩ := by
  rw [active,fillM]
  simp only [List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,if_false,if_pos e,evalWithAnswerFn_bind]
  cases e' : evalWithAnswerFn h (nl l) with
  | mk o st =>
    cases o with
    | none => simp only [evalWithAnswerFn_pure]; rfl
    | some v => simp only [pairsL]; rfl

theorem pushR (e : a.length ≠ b.length) :
    active h nl nr (n+1) ⟨l,r,a,b,[]⟩ =
      match evalWithAnswerFn h (nr r) with
      | (none,_) => none
      | (some v,r') => active h nl nr n ⟨l,r',a,(b ++ [v]),pairs 19 a [v]⟩ := by
  rw [active,fillM]
  simp only [List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,if_false,if_neg e,evalWithAnswerFn_bind]
  cases e' : evalWithAnswerFn h (nr r) with
  | mk o st =>
    cases o with
    | none => simp only [evalWithAnswerFn_pure]; rfl
    | some v => simp only [pairsR]; rfl

theorem dead {u : Option VT} (e : u.map VT.val = none) : u = none := Option.map_eq_none_iff.mp e
theorem live {u : Option VT} {v : Node} (e : u.map VT.val = some v) :
    ∃ w, u = some w ∧ w.val = v := by
  cases u with
  | none => contradiction
  | some a => exact ⟨a,rfl,Option.some.inj e⟩
#print axioms pushL
#print axioms pushR
end
end Alias29.Shortage.Replay
