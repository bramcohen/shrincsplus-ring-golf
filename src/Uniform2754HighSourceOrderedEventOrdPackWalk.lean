import Alias29FastRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw

open _root_.Alias29.Alphabet _root_.Alias29.FastRows

def cut (b i : Nat) (T : Nat → Bool) (d : Nat) :=
  if T d then digit (word (lookup b) i) d else cap b + 1

def weight (b i : Nat) (T : Nat → Bool) :=
  let u := cut b i T
  cnt b (u 0) (u 1) (u 2) (u 3)

def walk (b i : Nat) (mask : Nat → Bool) (stay join : Nat → Nat) (z : Nat) :
    Nat → (Nat → Bool) → Bool → Nat
  | 0, T, c => weight b i T * (if c then z else 1)
  | n+1, T, c =>
    let d := 3-n
    if c then
      if mask d then 1024 * walk b i mask stay join z n (fun j => if j = d then true else T j) true
      else 1024 * (walk b i mask stay join z n T false + walk b i mask stay join z n T true)
    else stay d * walk b i mask stay join z n T false +
         join d * walk b i mask stay join z n T true

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Raw
