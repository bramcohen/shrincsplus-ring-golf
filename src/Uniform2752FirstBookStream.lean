import Uniform2754HighSourceOrbitFirstScreen
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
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
