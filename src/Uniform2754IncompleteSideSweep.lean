import Uniform2754IncompleteSidePlanes
import Uniform2754IncompleteSideNumbers

namespace Uniform2754.SideEval.Wide

/-- A row holds charges in decreasing order of start. A pending endpoint
    stores its prices at the breakpoints of the cumulative row. -/
abbrev Items := List (Nat × Nat)
abbrev Live := List (Nat × Items)
abbrev Frame := Items × Live × Bool

def emptyFrame : Frame := ([],[],true)

def insertEnd (b : Nat) (v : Items) : Live → Live
  | [] => [(b,v)]
  | (y,z)::l => bif Nat.ble (start y) (start b) then (b,v)::(y,z)::l
    else (y,z)::insertEnd b v l

def trim (hi : Nat) : Live → Live
  | [] => []
  | (y,z)::l => bif Nat.ble (start y) hi then (y,z)::l else trim hi l

def prices (chargeAt : Nat → Nat) : Items → Nat → Items
  | [],v => [(0,chargeAt v)]
  | (x,z)::l,v => (x,chargeAt v)::prices chargeAt l (Nat.add v z)

def lookup (a : Nat) : Items → Nat
  | [] => 0
  | (x,v)::l => bif Nat.ble x a then v else lookup a l

def collect (stride r lo hi : Nat) : Live → Items
  | [] => []
  | (y,z)::l => bif Nat.ble lo (start y) then
      (start y,Nat.shiftLeft (lookup hi z) (Nat.mul (Nat.sub y r) stride)) ::
        collect stride r lo hi l
    else []

def advance (cost : Nat → Nat → Nat) (fits : Nat → Nat → Bool)
    (scale stride gap r : Nat) (s : Frame) : Frame :=
  let live := insertEnd (r+1) (prices (cost (r+1)) s.1 scale) (trim (r+gap) s.2.1)
  let lower := if r = 0 then 0 else start r - gap + gap + 1
  let row := collect stride r lower (r+gap) live
  (row,live,s.2.2 && fits r (scale + tally 0 row))

def sweep (cost : Nat → Nat → Nat) (fits : Nat → Nat → Bool)
    (scale stride gap stop : Nat) (seed : Frame) : Nat → Frame
  | 0 => seed
  | k+1 => advance cost fits scale stride gap (stop-(k+1))
      (sweep cost fits scale stride gap stop seed k)

/-- Drop breakpoints above all remaining query thresholds. -/
def compact (a : Nat) (s : Frame) : Frame :=
  (s.1,s.2.1.map fun u => (u.1,u.2.dropWhile fun e => decide (a < e.1)),s.2.2)

def segment (cost : Nat → Nat → Nat) (fits : Nat → Nat → Bool)
    (scale stride gap lo hi : Nat) (seed : Frame) : Frame :=
  compact (lo+gap) (sweep cost fits scale stride gap hi seed (hi-lo))

def proposals (run : Nat → Nat → Frame → Frame) : List Nat → Nat → Frame → List Frame
  | [],_,_ => []
  | lo::rest,hi,z =>
    let t := run lo hi z
    t :: proposals run rest lo t

/-- The first output allows the age-zero endpoint. The second excludes it. -/
def roots (scale stride gap : Nat) (s : Frame) : Nat × Nat :=
  let rest := s.2.1.filter fun e => e.1 != 1024
  (scale + tally 0 s.1,scale + tally 0 (collect stride 0 0 gap rest))

/-- Every proposed frame must agree with the recurrence at its boundary. -/
inductive Chain (run : Nat → Nat → Frame → Frame) : Nat → Frame → Frame → Prop where
  | done (z : Frame) : Chain run 0 z z
  | step {lo hi : Nat} {z z' result : Frame} : lo ≤ hi → run lo hi z = z' →
      Chain run lo z' result → Chain run hi z result

def isolate (w t n k z : Nat) :=
  (z >>> (k*w)) &&& (ones (t*w) n * ((1 <<< w)-1))

def pairedTotal (w t n k a b : Nat) :=
  ((isolate w t n k a * isolate w t n k b) >>> ((n-1)*(t*w))) &&& ((1 <<< (t*w))-1)

#print axioms segment
end Uniform2754.SideEval.Wide
