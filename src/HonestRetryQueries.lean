import HonestRetryTransfer

/-! A consecutive stream of message queries on a cyclic salt space. The
first salt can depend on the hash table outside that stream. Split off the
entire set of message queries, rotate it by the starting salt, then expose
the prefix. This also covers prefixes crossing the end of the salt space. -/

open OracleComp ShrincsGolf
open scoped Classical
namespace Alias29.Contest
noncomputable section

variable {X I : Type} {N fuel : Nat}

/-- The rest of a table after reserving an injective family of queries. -/
abbrev Outside (q : I ↪ X) := {x : X // x ∉ Set.range q} → BitVec 256

def splitQueries (q : I ↪ X) :
    (X → BitVec 256) ≃ Outside q × (I → BitVec 256) :=
  (Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range q) (fun _ => BitVec 256)).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.ofInjective q q.injective).symm.arrowCongr (Equiv.refl _))))

theorem splitQueries_apply (q : I ↪ X) (g : X → BitVec 256) :
    splitQueries q g = (fun x => g x.val, fun i => g (q i)) := rfl

def counters (len : fuel ≤ N) : Fin fuel ↪ ZMod N where
  toFun i := i.val
  inj' := by
    intro i j h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le len),
      Nat.mod_eq_of_lt (j.isLt.trans_le len)] at e
    exact Fin.ext e

/-- The environment consists of non-message queries and unused salts.
Only the first component selects the start. -/
def saltSplit (q : ZMod N ↪ X) (start : Outside q → ZMod N) (len : fuel ≤ N) :
    (X → BitVec 256) ≃ (Outside q × Outside (counters len)) × (Fin fuel → BitVec 256) :=
  (splitQueries q).trans <|
    (Equiv.prodShear (Equiv.refl _) fun y =>
      ((Equiv.addLeft (start y)).symm.arrowCongr (Equiv.refl _)).trans
        (splitQueries (counters len))).trans (Equiv.prodAssoc _ _ _).symm

theorem saltSplit_apply (q : ZMod N ↪ X) (start : Outside q → ZMod N)
    (len : fuel ≤ N) (g : X → BitVec 256) :
    let y : Outside q := fun x => g x.val
    saltSplit q start len g =
      ((y, fun r => g (q (start y + r.val))), fun i => g (q (start y + i.val))) := rfl

open Alias29.SignRetry

/-- In the consecutive-salt case the pointwise cover can use the actual
hash answers at successive addresses. No distributional premise remains.
The state and visit may also use the non-message part of the hash table. -/
theorem CostBound.earlyMass_le_of_queries [NeZero N] {α S : Type}
    {p : OracleComp HashSpec (RunResult α)} (model : CostBound p BUDGET_SIGN)
    {lost : OracleComp HashSpec Bool} {form : RateForm}
    {slots : Nat} (hn : 2^25 ≤ fuel) (hk : 26 ≤ slots)
    (q : ZMod N ↪ model.queries) (start : Outside q → ZMod N) (len : fuel ≤ N)
    (visit : Outside q → Visit S (BitVec 256)) (state : Outside q → S)
    (safe : Outside q → S → Prop)
    (init : ∀ y, safe y (state y))
    (rates : ∀ y, Valid (visit y) (safe y) fuel slots form)
    (cover : ∀ g, model.EarlyFailure lost g →
      let y : Outside q := fun x => g x.val
      exhausted (visit y) fuel slots (state y) (fun i => g (q (start y + i.val))) = true) :
    model.earlyMass lost ≤ 1 / (2 : ℝ)^389 := by
  exact model.earlyMass_le_of_retry (lost := lost) hn hk
    ((Equiv.prodUnique _ Unit).trans (saltSplit q start len))
    (fun y => visit y.1) (fun y => state y.1) (fun y => safe y.1)
    (fun y => init y.1) (fun y => rates y.1) (fun g _ => cover g)

#print axioms splitQueries_apply
#print axioms counters
#print axioms saltSplit_apply
#print axioms CostBound.earlyMass_le_of_queries
end
end Alias29.Contest
