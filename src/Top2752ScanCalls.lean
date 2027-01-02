import Top2752Scan

/-!
# Hash calls of the first pass of the 2,752 HT3 scan

Status: proves at most 59,570 hash calls for the first pass under every hash; not shown: any tie to the image, the recovery pass's calls, or one block per call.

Statement.

* `St.size` counts the entries of a scan state (all nodes of the subtree).
* `nextP_calls` / `fillP_calls`: every hash call of the lazy pass adds exactly one entry:
  `calls h (nextP T S st) + st.size = (evalWithAnswerFn h (nextP T S st)).2.size`.
* `St.Capped S st`: every node holds at most its cap (5 at a leaf, `capAt j` at a join);
  it is kept by every step, and then `st.size ≤ capTotal S`.
* `firstPass_calls : calls h (firstPass T) ≤ 59570` for every hash `h` and triples `T`,
  `59570 = capTotal (shape 9 2) + capTotal (shape 9 3)` (the caps of nodes 2 to 823).

What is tied to the image: nothing beyond `Top2752Scan`; these are facts about its Lean
functions.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Contest (calls calls_bind calls_pure calls_hQuery)
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false

def St.size : St → Nat
  | .tip es => es.length
  | .join es l r _ _ => es.length + l.size + r.size

def capTotal : Shape → Nat
  | .tip _ => 5
  | .join j l r => capAt j + capTotal l + capTotal r

def St.Capped : Shape → St → Prop
  | .tip _, .tip es => es.length ≤ 5
  | .join j sl sr, .join es l r _ _ => es.length ≤ capAt j ∧ St.Capped sl l ∧ St.Capped sr r
  | _, _ => False

theorem size_le : ∀ (S : Shape) (st : St), St.Capped S st → st.size ≤ capTotal S
  | .tip _, .tip es, h => h
  | .tip _, .join _ _ _ _ _, h => absurd h (by simp [St.Capped])
  | .join _ _ _, .tip _, h => absurd h (by simp [St.Capped])
  | .join j sl sr, .join es l r _ _, h => by
    have a := size_le sl l h.2.1
    have b := size_le sr r h.2.2
    show es.length + l.size + r.size ≤ capAt j + capTotal sl + capTotal sr
    have := h.1
    omega

theorem init_capped : ∀ S : Shape, St.Capped S (St.init S)
  | .tip _ => Nat.zero_le _
  | .join _ l r => ⟨Nat.zero_le _, init_capped l, init_capped r⟩

def CountedBy (h : Hash) (cost : (α : Type) → OracleComp HashSpec α → Nat) (S : Shape)
    (n : St → OracleComp HashSpec (Bool × St)) : Prop :=
  ∀ st, St.Capped S st →
    cost _ (n st) + st.size = (evalWithAnswerFn h (n st)).2.size ∧
    St.Capped S (evalWithAnswerFn h (n st)).2

theorem fillP_countedBy (h : Hash) (cost : (α : Type) → OracleComp HashSpec α → Nat)
    (hbind : ∀ {α β : Type} (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β),
      cost _ (p >>= k) = cost _ p + cost _ (k (evalWithAnswerFn h p)))
    (hpure : ∀ {α : Type} (a : α), cost _ (pure a) = 0)
    (j : Nat) (sl sr : Shape) (nl nr : St → OracleComp HashSpec (Bool × St))
    (cl : CountedBy h cost sl nl) (cr : CountedBy h cost sr nr) :
    ∀ (f : Nat) (x : Half), St.Capped sl x.l → St.Capped sr x.r →
      cost _ (fillP j nl nr f x) + x.l.size + x.r.size =
        (evalWithAnswerFn h (fillP j nl nr f x)).2.l.size +
          (evalWithAnswerFn h (fillP j nl nr f x)).2.r.size ∧
      St.Capped sl (evalWithAnswerFn h (fillP j nl nr f x)).2.l ∧
      St.Capped sr (evalWithAnswerFn h (fillP j nl nr f x)).2.r
  | 0, x, hl, hr => ⟨by simp [fillP, hpure], hl, hr⟩
  | f + 1, x, hl, hr => by
    unfold fillP
    split
    · exact ⟨by simp [hpure], hl, hr⟩
    · split
      · rw [hbind, evalWithAnswerFn_bind]
        obtain ⟨c1, k1⟩ := cl x.l hl
        generalize evalWithAnswerFn h (nl x.l) = y at c1 k1
        split
        · obtain ⟨c2, k2, k3⟩ := fillP_countedBy h cost hbind hpure j sl sr nl nr cl cr f
            ⟨y.2, x.r, x.s + 1, newP j y.2.es x.r.es x.s⟩ k1 hr
          refine ⟨?_, k2, k3⟩
          simp only at c2
          omega
        · refine ⟨?_, k1, hr⟩
          simp only [hpure, evalWithAnswerFn_pure]
          omega
      · rw [hbind, evalWithAnswerFn_bind]
        obtain ⟨c1, k1⟩ := cr x.r hr
        generalize evalWithAnswerFn h (nr x.r) = y at c1 k1
        split
        · obtain ⟨c2, k2, k3⟩ := fillP_countedBy h cost hbind hpure j sl sr nl nr cl cr f
            ⟨x.l, y.2, x.s + 1, newP j x.l.es y.2.es x.s⟩ hl k1
          refine ⟨?_, k2, k3⟩
          simp only at c2
          omega
        · refine ⟨?_, hl, k1⟩
          simp only [hpure, evalWithAnswerFn_pure]
          omega

theorem nextP_countedBy (h : Hash) (T : List (Node × Node × Node))
    (cost : (α : Type) → OracleComp HashSpec α → Nat)
    (hbind : ∀ {α β : Type} (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β),
      cost _ (p >>= k) = cost _ p + cost _ (k (evalWithAnswerFn h p)))
    (hpure : ∀ {α : Type} (a : α), cost _ (pure a) = 0)
    (htip : ∀ j n, cost _ (tipP T j n) = 1)
    (hask : ∀ j l r p, cost _ (askP j l r p) = 1) :
    ∀ S : Shape, CountedBy h cost S (nextP T S)
  | .tip j => by
    intro st hs
    cases st with
    | join es l r s q => exact absurd hs (by simp [St.Capped])
    | tip es =>
      unfold nextP
      split
      · rw [hbind, htip, evalWithAnswerFn_bind]
        simp only [hpure, evalWithAnswerFn_pure]
        refine ⟨?_, ?_⟩
        · show 1 + 0 + es.length = (es ++ [_]).length
          rw [List.length_append, List.length_singleton]; omega
        · show (es ++ [_]).length ≤ 5
          rw [List.length_append, List.length_singleton]; omega
      · exact ⟨by simp [hpure], hs⟩
  | .join j tl tr => by
    have cl := nextP_countedBy h T cost hbind hpure htip hask tl
    have cr := nextP_countedBy h T cost hbind hpure htip hask tr
    intro st hs
    cases st with
    | tip es => exact absurd hs (by simp [St.Capped])
    | join es l r s q =>
      obtain ⟨hc, hl, hr⟩ := hs
      unfold nextP
      split
      · rw [hbind, evalWithAnswerFn_bind]
        obtain ⟨c1, k1, k2⟩ := fillP_countedBy h cost hbind hpure j tl tr (nextP T tl)
          (nextP T tr) cl cr (tl.cap + tr.cap) ⟨l, r, s, q⟩ hl hr
        generalize evalWithAnswerFn h (fillP j (nextP T tl) (nextP T tr) (tl.cap + tr.cap)
          ⟨l, r, s, q⟩) = x at c1 k1 k2
        obtain ⟨bb, y⟩ := x
        cases bb with
        | false =>
          refine ⟨?_, hc, k1, k2⟩
          simp only [hpure, evalWithAnswerFn_pure, St.size] at c1 ⊢
          omega
        | true =>
          cases hq : y.q with
          | nil =>
            simp only
            refine ⟨?_, hc, k1, k2⟩
            simp only [hpure, evalWithAnswerFn_pure, St.size] at c1 ⊢
            omega
          | cons p q' =>
            simp only
            rw [hbind, hask, evalWithAnswerFn_bind]
            simp only [hpure, evalWithAnswerFn_pure]
            refine ⟨?_, ?_, k1, k2⟩
            · simp only [St.size, List.length_append, List.length_singleton] at c1 ⊢
              omega
            · show (es ++ [_]).length ≤ capAt j
              rw [List.length_append, List.length_singleton]; omega
      · exact ⟨by simp [hpure], ⟨hc, hl, hr⟩⟩

variable (h : Hash) (T : List (Node × Node × Node))

def Counted (S : Shape) (n : St → OracleComp HashSpec (Bool × St)) : Prop :=
  CountedBy h (fun _ => calls h) S n

theorem fillP_calls (j : Nat) (sl sr : Shape) (nl nr : St → OracleComp HashSpec (Bool × St))
    (cl : Counted h sl nl) (cr : Counted h sr nr) :
    ∀ (f : Nat) (x : Half), St.Capped sl x.l → St.Capped sr x.r →
      calls h (fillP j nl nr f x) + x.l.size + x.r.size =
        (evalWithAnswerFn h (fillP j nl nr f x)).2.l.size +
          (evalWithAnswerFn h (fillP j nl nr f x)).2.r.size ∧
      St.Capped sl (evalWithAnswerFn h (fillP j nl nr f x)).2.l ∧
      St.Capped sr (evalWithAnswerFn h (fillP j nl nr f x)).2.r :=
  fillP_countedBy h (fun _ => calls h) (fun p k => calls_bind h p k) (fun a => calls_pure h a)
    j sl sr nl nr cl cr

theorem nextP_calls : ∀ S : Shape, Counted h S (nextP T S) :=
  nextP_countedBy h T (fun _ => calls h) (fun p k => calls_bind h p k) (fun a => calls_pure h a)
    (fun j n => by simp [tipP, calls_bind, calls_hQuery, calls_pure])
    (fun j l r p => by simp [askP, calls_bind, calls_hQuery, calls_pure])

theorem capTotal_root : capTotal rootShapes.1 + capTotal rootShapes.2 = 59570 := by
  decide +kernel

theorem init_size : ∀ S : Shape, (St.init S).size = 0
  | .tip _ => rfl
  | .join _ l r => by
    show 0 + (St.init l).size + (St.init r).size = 0
    rw [init_size l, init_size r]

/-- The first pass with the two subshapes as parameters. -/
def passCalls (S1 S2 : Shape) : OracleComp HashSpec Outcome := do
  let x ← fillP 1 (nextP T S1) (nextP T S2) (S1.cap + S2.cap) ⟨St.init S1, St.init S2, 0, []⟩
  pure (decide1 x.2)

theorem passCalls_le (S1 S2 : Shape) : calls h (passCalls T S1 S2) ≤ capTotal S1 + capTotal S2 := by
  obtain ⟨c1, k1, k2⟩ := fillP_calls h 1 S1 S2 (nextP T S1) (nextP T S2) (nextP_calls h T _)
    (nextP_calls h T _) (S1.cap + S2.cap) ⟨St.init S1, St.init S2, 0, []⟩
    (init_capped _) (init_capped _)
  have s1 := size_le _ _ k1
  have s2 := size_le _ _ k2
  have z1 := init_size S1
  have z2 := init_size S2
  unfold passCalls
  rw [calls_bind, calls_pure]
  simp only at c1
  omega

theorem firstPass_calls : calls h (firstPass T) ≤ 59570 :=
  capTotal_root ▸ passCalls_le h T rootShapes.1 rootShapes.2

#print axioms size_le
#print axioms init_capped
#print axioms fillP_calls
#print axioms nextP_calls
#print axioms capTotal_root
#print axioms init_size
#print axioms passCalls_le
#print axioms firstPass_calls
end Alias29.U2752.Top
