import Uniform2754ChainWarmProofTraceLagTri

namespace WarmCore.Intake.Light.Lag.Horner

abbrev Lines := List (Nat × Nat)
abbrev Deck := List (Lines × Lines)
abbrev Vector := List Nat
abbrev Rows := List Vector
def width := 384
def field := 288
def step (q : Nat) := width*(q+1)
def block (q L : Nat) := step q * (L+1)
def trim (q L j n : Nat) := n % (1 <<< (block q L * (L+1-j)))

def plusC (q L : Nat) (rich : Bool) (b v : Nat) :=
  if v = 0 then 0 else
  let x := step q
  let e := block q L
  let core := v + (v <<< (width + if rich then b else 0)) +
    (v <<< (e+x+b)) + (v <<< e)
  trim q L 0 (if rich then core + ((2^b-1)*(v <<< (e+width))) else core)

def unused (q L : Nat) : Nat → Nat
  | 0 => 1
  | j+1 =>
    let v := unused q L j
    trim q L 0 (v + (v <<< width) + (v <<< block q L) + (v <<< (block q L+step q)))

def lastStage (q L : Nat) (rich : Bool) (n word : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    if word = 0 then 0 else
    let lo := word % (1 <<< field)
    let hi := (word >>> field) % (1 <<< field)
    let acc := lastStage q L rich (n-1) (word >>> (2*field)) j
    plusC q L rich 1 acc + lo*unused q L n +
      (if hi=0 then 0 else hi*plusC q L rich 2 (unused q L (n-1)))

def midStep (q L t a b v prev : Nat) :=
  let core := if v=0 then 0 else v+(v <<< (width+1))+(v <<< (block q L+1))
  let more := if t=0 then a+b+(b <<< (width+2))+(b <<< (block q L+2))
    else if t=1 then 4*b else 0
  trim q L t (core+2*prev+more)

def pushG (q L a b t prev : Nat) : Vector → Vector
  | [] => []
  | v::tail => midStep q L t a b v prev :: pushG q L a b (t+1) v tail

def middle (q L : Nat) (rich : Bool) (n : Nat) : Lines → Vector
  | [] => List.replicate (L+1) 0
  | row::tail =>
    let a := lastStage q L rich n row.1 (n+1)
    let b := lastStage q L rich (n-1) row.2 n
    pushG q L a b 0 0 (middle q L rich (n-1) tail)

def pushH (q L y t a b h prev : Nat) : Vector → Vector
  | [] => []
  | v::tail =>
    let more := if h=0 then a + b*y + (b <<< (width+2)) else if h=1 then 4*b else 0
    trim q L (t+h) (v*y+(v <<< (width+1))+2*prev+more) :: pushH q L y t a b (h+1) v tail

def push (q L y t : Nat) (a b : Vector) : Rows → Rows
  | [] => []
  | row::tail => pushH q L y t (a.getD t 0) (b.getD t 0) 0 0 row :: push q L y (t+1) a b tail

def firstStage (q L : Nat) (rich : Bool) (y n : Nat) : Deck → Rows
  | [] => (List.range (L+1)).map fun t => List.replicate (L+1-t) 0
  | item::tail =>
    let a := middle q L rich n item.1
    let b := middle q L rich (n-1) item.2
    push q L y 0 a b (firstStage q L rich y (n-1) tail)
