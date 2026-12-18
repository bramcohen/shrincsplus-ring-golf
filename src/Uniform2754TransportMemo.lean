import Uniform2754TransportQueue
namespace Uniform2754.Menu.Transport
open Site
variable {I K L S : Type} [DecidableEq K] [DecidableEq L]

/-- First read of an address, indexed by the original request. -/
def lookup (key : I → K) (i : I) : List I → Option I
  | [] => none
  | j :: js => if key i = key j then some j else lookup key i js

def Same (k : I → K) (l : I → L) := ∀ i j, k i = k j ↔ l i = l j

theorem lookup_eq {k : I → K} {l : I → L} (h : Same k l) (i : I) (js : List I) :
    lookup k i js = lookup l i js := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [lookup,h i j,ih]

/-- 'next' can choose a request or stop using all prior disclosures.
    A repeated request uses its first index in the shared read list. -/
structure Control (I S : Type) where
  next : S → Option I
  advance : S → I → Option I → Option Label → S

def run (c : Control I S) (key : I → K) (showAt : I → Option Label) :
    ℕ → S → List I → S × List I
  | 0, s, log => (s,log)
  | n+1, s, log =>
    match c.next s with
    | none => (s,log)
    | some i =>
      let old := lookup key i log
      run c key showAt n (c.advance s i old (showAt (old.getD i)))
        (if old.isSome then log else log ++ [i])

theorem run_eq {k : I → K} {l : I → L} (h : Same k l)
    (c : Control I S) {u v : I → Option Label} (e : ∀ i, u i = v i)
    (n : ℕ) (s : S) (log : List I) :
    run c k u n s log = run c l v n s log := by
  induction n generalizing s log with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    cases c.next s with
    | none => rfl
    | some i => simp only [lookup_eq h,e]; exact ih _ _

variable {A B : Type} [DecidableEq A] [DecidableEq B]
def hide (a : Site A Label) (d : ℕ) (x : Label) (i : A) : Option Label :=
  if i = a.selected then none else some (rename a.selected x (a.val d) i)

theorem hidden (a : Site A Label) (d : ℕ) (x y : Label) (i : A) :
    hide a d x i = hide a d y i := by
  by_cases hi : i = a.selected <;> simp [hide,rename,hi]

def unary (a : Site A Label) (d : ℕ) (x : Label) (i : ↥a.seen) :=
  rename a.selected x (a.val d) i.val

theorem unary_eq (a : Site A Label) {d : ℕ} (hd : d ≤ 7) {x y : Label}
    (hx : x ∉ a.rivals d) (hy : y ∉ a.rivals d) : Same (unary a d x) (unary a d y) := by
  intro i j
  exact (a.renamed hd hx i.property j.property).trans (a.renamed hd hy i.property j.property).symm

def pair (a : Site A Label) (b : Site B Label) (x y : Label)
    (p : ↥a.seen × ↥b.seen) := (unary a 0 x p.1,unary b 0 y p.2)

theorem pair_eq (a : Site A Label) (b : Site B Label) {x y z w : Label}
    (hx : x ∉ a.rivals 0) (hy : y ∉ b.rivals 0)
    (hz : z ∉ a.rivals 0) (hw : w ∉ b.rivals 0) :
    Same (pair a b x y) (pair a b z w) := by
  intro i j
  simp only [pair,Prod.mk.injEq,unary_eq a (by decide : 0 ≤ 7) hx hz i.1 j.1,
    unary_eq b (by decide : 0 ≤ 7) hy hw i.2 j.2]

#print axioms run_eq
#print axioms pair_eq
end Uniform2754.Menu.Transport
