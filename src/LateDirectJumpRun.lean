import LateDirectGridRun

namespace Uniform2754.LateProduct.Fast.Bank.Run

structure Prices where
  fine : Table
  pool : Table

def family (u b : Nat) := if b = 0 then 0 else if b = 1 then
  (if u = 16 then 1 else if u = 32 then 2 else 3) else if b < 8 then 4 else 5

def poolGrid (u b n k E T : Nat) :=
  let r := n-k
  let h := min 2 r
  item false E T (band (den u b) 0 4)^h *
    (item false E T (band (den u b) 0 1)^(r-h) *
      item false E T (fun _ => num u b)^(n-k-r))

def tail (P : Table) (u b n : Nat) (X : Values) (i : Bool) (k c : Nat) :=
  let R := poolGrid u b n k 1 1 + 1
  let Z := poolGrid u b n k R 0
  total (fun d => if c ≤ d then
    times (Z / R^d % R * (den u b ^ (n-d) * (16*radix b)^(n-(k+d))))
      (subtotal P (family u b) k d X.pool i) else 0) (n-k+1)

def up4 (x : Nat) := (x+3)/4*4

def raise (t : Nat) := if t = 0 then 0 else 2

def depth (b age : Nat) (w : State) (j : Nat) :=
  if (b = 0 ∨ j ≤ 5) ∧ j+w.x+w.y ≤ 9 then min 3 (age+1) else 1

def count (n a : Nat) (w : State) (j : Nat) :=
  min (n-j) (up4 (w.x + if a = 1 then w.z else w.y))

def moved (n a : Nat) (w : State) (j d : Nat) : State :=
  if d = 1 then ⟨0,j,0,count n a w j,0,0,0⟩
  else if d = 2 then ⟨0,j,w.x,min (n-j-w.x) (up4 w.z),0,w.tx,0⟩
  else
    let r := min w.y (n-w.x-j)
    ⟨0,j,w.x,r,0,w.tx,if r=0 then 0 else w.ty⟩

def gain (X : Values) (j p y z ty tz : Nat) : Gains := fun o a s =>
  if 10 < s then X.pool o s else
    arg s fun k => arg (j-s) fun x => arg (raise a) fun tx =>
      X.fine o p ⟨k,x,y,z,tx,ty,tz⟩

def next (n b : Nat) (X : Values) (a : Nat) (w : State) (d : Nat) : Gains :=
  arg (w.k+d) fun j => arg (depth b a w j) fun p =>
  let v := moved n a w j p
  arg v.y fun y => arg v.z fun z => arg v.ty fun ty => arg v.tz fun tz =>
    gain X j p y z ty tz

def back (n : Nat) (X : Values) (a : Nat) (w : State) (d : Nat) (o : Bool) (s : Nat) :=
  arg (w.k+d) fun j => arg (j-s) fun x => arg (count n a w j) fun r =>
    X.fine o 1 ⟨s,x,0,r,if s < j then 2 else 0,0,0⟩

def inside (T : Table) (B R f k n b : Nat) (X : Values) (a : Nat) (w : State) (d e : Nat) :=
  arg (w.k+d) fun j => arg (depth b a w j) fun p =>
  let v := moved n a w j p
  arg v.y fun y => arg v.z fun z => arg v.ty fun ty => arg v.tz fun tz =>
  arg e fun r => arg (d-r) fun t =>
    pair B R fun i => product T f k r t i (gain X j p y z ty tz)

def outside (T : Table) (B R f k n : Nat) (X : Values) (a : Nat) (w : State) (d : Nat) :=
  arg d fun t => arg (w.k+t) fun j => arg (count n a w j) fun r =>
    pair B R (subtotal T f k t fun o s =>
      arg s fun m => arg (j-m) fun x => X.fine o 1 ⟨m,x,0,r,if m < j then 2 else 0,0,0⟩)

def combined (P : Prices) (u b n bits B R : Nat) (X : Values) (a : Nat) (w : State) :=
  let D := den u b
  let A := 16*radix b
  let f := family u b
  arg w.k fun k =>
  low D A n k (6-k) bits (flat u b n a w bits)
    (inside P.fine B R f k n b X a w) +
  middle D A n k bits (diagonal u b n a w bits)
    (outside P.pool B R f k n X a w)

def safe (u b n bits B R : Nat) (a : Nat) (w : State) :=
  w.k+w.x+w.y+w.z ≤ n ∧ grid false 1 1 u b n a w < 2^bits ∧
    budget (den u b) (16*radix b) n bits B + midBudget (den u b) (16*radix b) n bits B < R

instance (u b n bits B R a : Nat) (w : State) : Decidable (safe u b n bits B R a w) := by
  unfold safe
  infer_instance

def raw (P : Prices) (u b n C : Nat) (X : Values) (i : Bool) (a : Nat) (w : State) :=
  let bits := width b n
  let R := 2^8192
  if safe u b n bits C R a w then
    let z := combined P u b n bits C R X a w
    (if i then z/R else z%R) +
      arg w.k (fun k => tail P.pool u b n X i k (11-k))
  else C

def scale (u b n : Nat) := den u b ^ n * (4*(16*radix b)^(n+1)*1)
def unit (n : Nat) := 2^(38*n+89-240)
def upward (x d : Nat) := (x+(d-1))/d
def roundUp (n v : Nat) := unit n * upward v (unit n)

def charge (u b n bill x : Nat) :=
  roundUp n (bill + (if b=10 then 0 else upward x (scale u b n)) + 12)

def step (P : Prices) (u b n C : Nat) (I X : Values) : Values where
  fine i a w := charge u b n (I.fine i a w) (raw P u b n C X i a w)
  pool i k := charge u b n (I.pool i k) (tail P.pool u b n X i k 0)

end Uniform2754.LateProduct.Fast.Bank.Run
