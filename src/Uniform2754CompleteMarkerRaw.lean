import Std.Tactic

namespace Uniform2754.MarkerRaw

/-- Integer weights at a caller-specified common scale. -/
structure Term where
  marks : Nat
  late : Nat
  returns : Nat
  weight : Nat

abbrev Row := List Term

def up (x y : Nat) := (x+y-1)/y

def shift (j l r a b : Nat) (t : Term) : Term :=
  ⟨j+t.marks,l+t.late,r+t.returns,up (a*t.weight) b⟩

def scaleRow (a b : Nat) (P : Row) := P.map (shift 0 0 0 a b)

def units (date grade : Nat) (back : Bool) : Nat :=
  if back then
    if grade = 0 then 2^(10-min 9 (44-(date+1)))
    else 3 * 2^grade * 2^(10-min 10 (44-(date+1)))
  else if grade = 0 then 1024 else 1024 * (1+2^grade)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def top (date grade m x : Nat) :=
  units date grade true ^ x * units date grade false ^ (m-x)

def bottom (m x : Nat) := 1024^m * (fact x * fact (m-x))

def portion (date grade l m x : Nat) (P : Row) :=
  P.map (shift m l x (top date grade m x) (bottom m x))

def groupRow (date grade l m : Nat) (P : Row) :=
  (List.range (m+1)).flatMap (fun x => portion date grade l m x P)

end Uniform2754.MarkerRaw
