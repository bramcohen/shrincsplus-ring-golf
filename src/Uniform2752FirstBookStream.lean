import Mathlib.Tactic.Eval
import Uniform2754HighSourceOrbitFirstScreen
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
private def heightAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel+1, word, prev, acc =>
    if word ≤ 1 then acc else
    let t := word % 16
    let (d,n,b) := if t%4 < 3 then (1,t%4+1,2)
      else if t = 3 then (6,2,4)
      else if t = 7 then (1,4,4)
      else if t = 11 then (2,word/16%32+1,9)
      else (word/16%16,word/256%32+1,13)
    let h := (prev+d)%16
    let p := 16^n
    heightAux fuel (word >>> b) h (acc*p+h*((p-1)/15))

def unpackHeights (word : Nat) := heightAux 402 word 0 0

noncomputable section
set_option autoImplicit false

def steps (n len word : Nat) : List Nat :=
  (List.range len).map fun i => 16*(n-i) + (word >>> (4*i)) % 16

def streamAux (q z u d : Nat) : Nat → Nat → List (List Nat × List Nat)
  | 0, _ => []
  | m+1, word =>
    let t := 44-m
    let n := min (min 2049 (reach z t)) (reach d (t+1))
    let v := reach u t
    let a := n-v
    let b := v-(reach d t-q)
    (steps n a word, steps v b (word >>> (4*a))) ::
      streamAux q z u d m (word >>> (4*(a+b)))

def stream (q z u d word : Nat) := streamAux q z u d 44 word

theorem stream_book {q z u d : Nat} {xs : List (List Nat × List Nat)}
    (ok : good q z u d xs = true) : Book q z u d := witnessed ok

#print axioms stream_book
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
