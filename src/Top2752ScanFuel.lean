import Top2752Scan
import Alias29Sim

/-!
# The fuel of the first pass is never short

Status: proves that more fuel does not change the lazy pass of `Top2752Scan`; not shown:
anything about the image (KeygenTieRefinement.md, point 1).

Statement.
* `nextP_full`: a node at or above its cap returns `(false, st)` without a query.
* `nextP_grows`: on every branch, a step of `nextP` that returns `true` appended exactly one
  entry to the node's own list, which was below its cap (`PathInv`, so it holds for all answers).
* `room sl sr x`: the entries the two children can still add, `(sl.cap - |l|) + (sr.cap - |r|)`.
* `fillP_succ`: `room ≤ f → fillP (f + 1) x = fillP f x`; `fillP_fuel`: so any fuel
  `f + k` gives the same computation as `f`, and `nextP_fuel`: the fuel `tl.cap + tr.cap` in
  `nextP` is never short. The image has no fuel, so the refinement may use whatever fuel it needs.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base (PathInv PathInv.bind PathInv.congr PathInv.mono)
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false

variable (T : List (Node × Node × Node))

theorem pathInv_true {α : Type} (oa : OracleComp HashSpec α) : PathInv (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih => exact fun v => ih v

theorem nextP_full : ∀ (S : Shape) (st : St), S.cap ≤ st.es.length → nextP T S st = pure (false, st)
  | .tip j, .tip es, h => by
    have h' : ¬ es.length < 5 := by simp only [Shape.cap, St.es] at h; omega
    unfold nextP
    rw [if_neg h']
  | .tip _, .join _ _ _ _ _, _ => by unfold nextP; rfl
  | .join _ _ _, .tip _, _ => by unfold nextP; rfl
  | .join j tl tr, .join es l r s q, h => by
    have h' : ¬ es.length < capAt j := by simp only [Shape.cap, St.es] at h; omega
    unfold nextP
    rw [if_neg h']

/-- A step returning `true` appended one entry to the node's list, below its cap. -/
def Grows (S : Shape) (st : St) (r : Bool × St) : Prop :=
  r.1 = true → r.2.es.length = st.es.length + 1 ∧ st.es.length < S.cap

theorem nextP_grows : ∀ (S : Shape) (st : St), PathInv (Grows S st) (nextP T S st)
  | .tip j, .tip es => by
    unfold nextP
    split
    · rename_i hlen
      refine PathInv.bind (pathInv_true _) fun e _ => ?_
      intro _
      exact ⟨by simp [St.es], hlen⟩
    · intro h; cases h
  | .tip _, .join _ _ _ _ _ => by unfold nextP; intro h; cases h
  | .join _ _ _, .tip _ => by unfold nextP; intro h; cases h
  | .join j tl tr, .join es l r s q => by
    unfold nextP
    split
    · rename_i hlen
      refine PathInv.bind (pathInv_true _) fun x _ => ?_
      split
      · refine PathInv.bind (pathInv_true _) fun e _ => ?_
        intro _
        exact ⟨by simp [St.es], hlen⟩
      · intro h; cases h
    · intro h; cases h

/-- The entries the two children can still add. -/
def room (sl sr : Shape) (x : Half) : Nat := (sl.cap - x.l.es.length) + (sr.cap - x.r.es.length)

theorem fillP_zero (j : Nat) (nl nr : St → OracleComp HashSpec (Bool × St)) (x : Half) :
    fillP j nl nr 0 x = pure (!x.q.isEmpty, x) := rfl

theorem fillP_step (j : Nat) (nl nr : St → OracleComp HashSpec (Bool × St)) (f : Nat) (x : Half) :
    fillP j nl nr (f + 1) x =
      if !x.q.isEmpty then pure (true, x)
      else if x.s % 2 = 0 then
        nl x.l >>= fun y =>
          if y.1 then fillP j nl nr f ⟨y.2, x.r, x.s + 1, newP j y.2.es x.r.es x.s⟩
          else pure (false, { x with l := y.2 })
      else
        nr x.r >>= fun y =>
          if y.1 then fillP j nl nr f ⟨x.l, y.2, x.s + 1, newP j x.l.es y.2.es x.s⟩
          else pure (false, { x with r := y.2 }) := rfl

theorem fillP_succ (j : Nat) (sl sr : Shape) :
    ∀ (f : Nat) (x : Half), room sl sr x ≤ f →
      fillP j (nextP T sl) (nextP T sr) (f + 1) x = fillP j (nextP T sl) (nextP T sr) f x
  | 0, x, hr => by
    have fl : sl.cap ≤ x.l.es.length := by unfold room at hr; omega
    have fr : sr.cap ≤ x.r.es.length := by unfold room at hr; omega
    rw [fillP_step, fillP_zero, nextP_full T sl x.l fl, nextP_full T sr x.r fr]
    by_cases hq : x.q.isEmpty
    · simp only [hq, Bool.not_true, Bool.false_eq_true, if_false, pure_bind, ite_self]
    · simp only [hq, Bool.not_false, if_true]
  | f + 1, x, hr => by
    rw [fillP_step _ _ _ (f + 1), fillP_step _ _ _ f]
    split
    · rfl
    · split
      · refine PathInv.congr ((nextP_grows T sl x.l).mono fun y hy => ?_)
        split
        · rename_i ht
          obtain ⟨e1, e2⟩ := hy ht
          refine fillP_succ j sl sr f _ ?_
          unfold room at hr ⊢
          simp only
          omega
        · rfl
      · refine PathInv.congr ((nextP_grows T sr x.r).mono fun y hy => ?_)
        split
        · rename_i ht
          obtain ⟨e1, e2⟩ := hy ht
          refine fillP_succ j sl sr f _ ?_
          unfold room at hr ⊢
          simp only
          omega
        · rfl

theorem fillP_fuel (j : Nat) (sl sr : Shape) (f : Nat) (x : Half) (hr : room sl sr x ≤ f) :
    ∀ k : Nat, fillP j (nextP T sl) (nextP T sr) (f + k) x = fillP j (nextP T sl) (nextP T sr) f x
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, fillP_succ T j sl sr (f + k) x (by omega)]
    exact fillP_fuel j sl sr f x hr k

/-- The fuel of `nextP` is never short. -/
theorem nextP_fuel (j : Nat) (sl sr : Shape) (x : Half) (k : Nat) :
    fillP j (nextP T sl) (nextP T sr) (sl.cap + sr.cap + k) x =
      fillP j (nextP T sl) (nextP T sr) (sl.cap + sr.cap) x :=
  fillP_fuel T j sl sr _ x (by unfold room; omega) k

end Alias29.U2752.Top
