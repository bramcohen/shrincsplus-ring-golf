import Alias29ColumnPending
namespace Alias29.Shortage.Replay
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
section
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

variable (h : Hash) (nl nr : NextOne) (z : Sites → Ans)
abbrev runOne (h : Hash) (f : NextOne) (s : St) := evalWithAnswerFn h (f s)

theorem fill_eq (n : Nat) (l r : St) (a b : List VT) (xs L : List Sites) (ys R : List Top.Right)
    (ea : a.map VT.val = xs.map (val z)) (eb : b.map VT.val = ys.map rval)
    (fl : Feeds (runOne h nl) (L.map (val z)) (xs.map (val z)) l)
    (fr : Feeds (runOne h nr) (R.map rval) (ys.map rval) r) :
    active h nl nr n ⟨l,r,a,b,[]⟩ = res z (Top.fill (vis z) n L R xs ys) := by
  induction n generalizing l r a b xs ys L R with
  | zero => rw [active,fillM,evalWithAnswerFn_pure,Top.fill]; rfl
  | succ n ih =>
    have la : a.length = xs.length := by simpa using congrArg List.length ea
    have lb : b.length = ys.length := by simpa using congrArg List.length eb
    rw [Top.fill.eq_def]
    dsimp only
    by_cases step : xs.length = ys.length
    · rw [if_pos step,pushL h nl nr n l r a b (by omega)]
      cases L with
      | nil =>
        rw [List.map_nil,Feeds] at fl
        cases eq : evalWithAnswerFn h (nl l) with
        | mk o st =>
          have eo : o = none := (congrArg Prod.fst eq).symm.trans fl
          subst o
          rfl
      | cons i is =>
        rw [List.map_cons,Feeds] at fl
        obtain ⟨reply,tail⟩ := fl
        cases eq : evalWithAnswerFn h (nl l) with
        | mk o st =>
          unfold runOne at reply tail
          rw [eq] at reply tail
          by_cases dup : xs.any ((vis z).equal i) = true
          · rw [if_pos ((twin z i xs).mp dup)] at reply
            have eo : o = none := dead reply
            subst o
            simp only [if_pos dup]; rfl
          · have clean := mt (twin z i xs).mpr dup
            rw [if_neg clean] at reply
            obtain ⟨v,ev,vv⟩ := live (u:=o) reply
            subst o
            simp only [if_neg dup]
            refine Eq.trans (commit h nl nr z n ⟨st,r,a ++ [v],b,pairs 19 [v] b⟩
              (Top.first (vis z) [i] ys) (Top.fill (vis z) n is R (xs ++ [i]) ys) ?_ ?_) ?_
            · exact linked z [i] ys [v] b (by simp [vv]) eb
            · refine ih st r (a ++ [v]) b (xs ++ [i]) is ys R (by simp [ea,vv]) eb ?_ fr
              simpa using tail clean
            · cases Top.first (vis z) [i] ys <;> rfl
    · rw [if_neg step,pushR h nl nr n l r a b (by omega)]
      cases R with
      | nil =>
        rw [List.map_nil,Feeds] at fr
        cases eq : evalWithAnswerFn h (nr r) with
        | mk o st =>
          have eo : o = none := (congrArg Prod.fst eq).symm.trans fr
          subst o
          rfl
      | cons i is =>
        rw [List.map_cons,Feeds] at fr
        obtain ⟨reply,tail⟩ := fr
        cases eq : evalWithAnswerFn h (nr r) with
        | mk o st =>
          unfold runOne at reply tail
          rw [eq] at reply tail
          by_cases dup : i ∈ ys
          · rw [if_pos (List.mem_map_of_mem (f:=rval) dup)] at reply
            have eo : o = none := dead reply
            subst o
            simp only [if_pos dup]; rfl
          · have clean : rval i ∉ ys.map rval := by
              intro bad
              obtain ⟨j,hj,e⟩ := List.mem_map.mp bad
              exact dup (rval_inj e ▸ hj)
            rw [if_neg clean] at reply
            obtain ⟨v,ev,vv⟩ := live (u:=o) reply
            subst o
            simp only [if_neg dup]
            refine Eq.trans (commit h nl nr z n ⟨l,st,a,b ++ [v],pairs 19 a [v]⟩
              (Top.first (vis z) xs [i]) (Top.fill (vis z) n L is xs (ys ++ [i])) ?_ ?_) ?_
            · exact linked z xs [i] a [v] ea (by simp [vv])
            · refine ih l st a (b ++ [v]) xs L (ys ++ [i]) is ea (by simp [eb,vv]) fl ?_
              simpa using tail clean
            · cases Top.first (vis z) xs [i] <;> rfl
#print axioms fill_eq
end
end Alias29.Shortage.Replay
