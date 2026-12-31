import Uniform2754TransportQueue
namespace Uniform2754.Menu.Transport
open Site
variable {I K L S : Type} [DecidableEq K] [DecidableEq L]
def lookup (key : I → K) (i : I) : List I → Option I
 | [] => none
 | j :: js => if key i = key j then some j else lookup key i js
def Same (k : I → K) (l : I → L) := ∀ i j, k i = k j ↔ l i = l j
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
variable {A B : Type} [DecidableEq A] [DecidableEq B]
def hide (a : Site A Label) (d : ℕ) (x : Label) (i : A) : Option Label :=
 if i = a.selected then none else some (rename a.selected x (a.val d) i)
def unary (a : Site A Label) (d : ℕ) (x : Label) (i : ↥a.seen) :=
 rename a.selected x (a.val d) i.val
end Uniform2754.Menu.Transport
