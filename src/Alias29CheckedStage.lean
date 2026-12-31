import Alias29Host

namespace Alias29.Integer
set_option autoImplicit false
structure CheckedStage (q d : Nat) where
  v : Nat → Nat
  c : Nat → Nat
  V : v = uniform 16 q d
  C : c = phase 16 q d

namespace CheckedStage
variable {q d : Nat} (s : CheckedStage q d)
def a := uncached 16 q d s.v s.c
def b := fun k => broad 16 q (10-d) k (memo s.v)

def advance (data : List Tree)
    (w : Tree.test s.b (fetch data (2*d+1)) = true)
    (h : Tree.test s.a (fetch data (2*d+2)) = true) :
    CheckedStage q (d+1) where
  v := Tree.read s.b (fetch data (2*d+1))
  c := Tree.read s.a (fetch data (2*d+2))
  V := cached _ _ _ w (by unfold b; rw [s.V]; rfl)
  C := cached _ _ _ h (by
    have e : firstWidth 16 (11-d) = 16 := by unfold firstWidth; split <;> rfl
    exact phaseNext 16 q d s.v s.c (by rw [e]; exact s.V) (by rw [e]; exact s.C))

#print axioms advance
end CheckedStage
end Alias29.Integer
