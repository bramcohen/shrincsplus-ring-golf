namespace ShrincsGolfCandidate.Match
section disc
variable {V : Type}
def newp (r : V → V → Bool) (xs ys : List V) (s : Nat) : List (V × V) :=
 if s % 2 = 0 then xs[s / 2]?.toList.flatMap fun x => ((ys.take (s / 2)).filter fun y => r x y).map fun y => (x, y)
 else ys[s / 2]?.toList.flatMap fun y => ((xs.take (s / 2 + 1)).filter fun x => r x y).map fun x => (x, y)
def disc (r : V → V → Bool) (xs ys : List V) : Nat → List (V × V)
 | 0 => []
 | s + 1 => disc r xs ys s ++ newp r xs ys s
end disc
end ShrincsGolfCandidate.Match
