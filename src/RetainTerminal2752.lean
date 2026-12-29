import RetainMaskWeight2752
import RetainPlan2752

namespace RetainPacked2752
set_option autoImplicit false

abbrev Cells := Fin 4 → State → Nat → Nat → Nat → Nat

def lastWeight (u q : Nat) (w : State) (j : Nat) :=
  let E := j%(q+1)
  let L := j/(q+1)
  if w.k+w.x+E+L ≤ q then
    incoming u 7 q w j * 4096^(q-(E+L)) * 23120^(q-(w.k+E+L))
  else 0

def lastMask (u q : Nat) (C : Cells) (d : Fin 4) (inc fst : Bool)
    (w : State) (E L s m : Nat) :=
  let l := dueWord inc d m
  if m.testBit d.val then
    if fst = false ∨ 0 < pop l then
      pay (maskWeight u q w.k E L l m s)
        (C d {w with k := w.k+E+L} s m (pop l))
    else 0
  else 0

def lastRow (u q : Nat) (C : Cells) (d : Fin 4) (inc fst : Bool)
    (w : State) (E L : Nat) :=
  add (fun s => add (lastMask u q C d inc fst w E L s) 16) (w.k+E+L+1)

def lastPrice (u q : Nat) (C : Cells) (fst : Bool) : Price :=
  fun inc _ w => add (fun j => pay (lastWeight u q w j)
    (tags fun d => lastRow u q C d inc fst w (j%(q+1)) (j/(q+1)))) ((q+1)^2)

def total (s : Config) (C : Cells) := score s (lastPrice s.u s.q C)

end RetainPacked2752
