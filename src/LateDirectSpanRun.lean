import LateDirectEndRun

namespace Uniform2754.LateProduct.Fast.Bank.Run.Span

abbrev Matrix := Nat → Nat → Nat → Nat
abbrev Row := Nat → Nat

def bits (n : Nat) := 224+13*n

def seed (n : Nat) (keep : Nat → Bool) (T : Matrix) (a : Nat) :=
  total (fun d => if keep d then
    (total (fun r =>
      if a+r+d ≤ n then T d a r <<< (bits n*r) else 0) (n+1)) <<< (bits n*(d*(n+1)))
    else 0) (n+1)

structure Step where
  idle : Nat
  fresh : Nat
  joins : Nat
  select : Nat

def more (n : Nat) (t : Step) (f : Row) (a : Nat) :=
  let v := f a
  Nat.add (Nat.add (Nat.mul t.idle v) (Nat.mul t.fresh (v >>> bits n)))
    (Nat.add (times t.joins (arg (a+1) f)) (times t.select (v >>> (bits n*(n+1)))))

def power (n : Nat) (t : Step) (f : Row) (m : Nat) :=
  arg m fun k => Nat.rec (motive := fun _ => Row) f (fun _ g => more n t g) k

def period (p : Nat) := if p<40 then if p<36 then 36 else 40 else 44
def lag (p : Nat) := period p - (p+1)
def degree (p d : Nat) := decide (3 ≤ d ∧ d ≤
  (if p < 40 then if p ≤ 35 then min 10 (43-p) else 10 else 2^(44-p)+1))
def bucket (p d : Nat) := if d ≤ 2+lag p then 0 else if d ≤ 6+lag p then 1 else 2
def peak (p i : Nat) := if i=0 then 2+lag p else if i=1 then 6+lag p else 28

def pooled (p a : Nat) : Step :=
  let L := lag p
  if a=5 then
    ⟨if p<40 then 2048-2048/2^L else 2048,if p<36 then 8-8/2^L else 0,2048/2^L,0⟩
  else if a=4 then ⟨if p<40 then 2048 else 2049,1,1,1⟩
  else ⟨if p<40 then 2048 else 2052,if p<36 then 8 else 16,4,8⟩

def detailed (p m a v : Nat) : Step :=
  let L := lag p
  if a=0 then
    ⟨2048,if p<36 then max (2*v) (2^(3-L)) else 16,0,if 7+L ≤ m then 2*v else 0⟩
  else if a=1 then
    ⟨2048,if p<36 then 2*v else if p<40 then 8 else 16,0,if 3+L ≤ m then 2*v else 0⟩
  else if a=2 then
    ⟨if p<40 then 2048 else 2048+v,if p<40 then 2*v else 8,v,2*v⟩
  else pooled p a

def pool (T : Matrix) (n p j s : Nat) :=
  let f := seed n (degree p) T
  let x := power n (pooled p 4) f (n-s-(j-s))
  let y := power n (pooled p 0) x (j-s)
  power n (pooled p 5) y s 0 &&& (2^bits n-1)

def part (n p m a D K : Nat) (f : Row) :=
  power n (detailed p m a 4) (power n (detailed p m a 1) f (D-K)) (min D K)

def badge (t : Nat) := if t=0 then 0 else 1

def piece (T : Matrix) (n p : Nat) (w : State) (o : Bool) (j s i : Nat) :=
  let z := min (w.y+w.z) (n-w.x-max j s)
  let m := peak p i
  let f := seed n (fun d => degree p d && decide (bucket p d = i)) T
  let h := power n (detailed p m 5 1) f s
  let a := power n (detailed p m 4 1) h (n-w.x-max j s-z)
  let b := part n p m 2 z (badge w.ty + badge w.tz) a
  let c := part n p m 1 w.x (badge w.tx) b
  part n p m 0 (j-s) (if o then 1 else 0) c 0 &&& (2^bits n-1)

def fine (T : Matrix) (n p : Nat) (w : State) (o : Bool) (j s : Nat) :=
  if w.x + max j s ≤ n then
    let g := piece T n p w o j s
    g 0 + (g 1 + g 2)
  else 0

def prices (U : Nat → Matrix) (n b : Nat) : Ends where
  fine c := fine (U (4*b+c)) n (4*b+c)
  pool c := pool (U (4*b+c)) n (4*b+c)

end Uniform2754.LateProduct.Fast.Bank.Run.Span
