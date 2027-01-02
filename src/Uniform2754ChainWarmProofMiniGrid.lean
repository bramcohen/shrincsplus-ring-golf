import Mathlib.Tactic.Eval
import Uniform2754ChainWarmProofMini
namespace WarmMini.Tail
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 160000
def factor (v : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 0
  | m+1,n+1 => v n * factor v m n
def split (h k n : Nat) (v : Nat → Nat) (lower : Row) : Nat → Nat
  | 0 => via n fun p => via k (lower p)
  | m+1 =>
    let i:=m+1
    split h k n v lower m + ((coeff^i+fact i-1)/fact i)*factor v i n*
       (via (n-i) fun p => via (k-i*h) (lower p))
def body (code h : Nat) (v : Nat → Nat) (draws : Nat → Draw) (lower : Row)
    (base : Nat → Nat) (n : Nat) (prev : Nat → Nat) (k : Nat) :=
  if k=0 then base n else
    let op := (code >>> (2*(k-1)))%4
    if op=1 then (if n=0 then 0 else draws (n-1) prev k) else
    if op=2 then split h k n v lower (min n ((k+h-1)/h)) else base n
def row (code h : Nat) (v : Nat → Nat) (draws : Nat → Draw) (lower : Row) (base : Nat → Nat) : Row
  | 0 => body code h v draws lower base 0 (fun _ => 0)
  | i+1 => body code h v draws lower base (i+1) (row code h v draws lower base i)
def fixed (n : Nat) := unit n 0
def v4 (B n : Nat) := (if n=0 then 66560 else 74496)+384*B
def dx4 (B : Nat) : Row := row 0x0 4 (v4 B) (fun n prev k => draw 4 k (v4 B n) prev) noMore fixed
def v12 (B n : Nat) := (if n=0 then 33792 else 37248)+192*B
def dx12 (B : Nat) : Row := row 0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555550000000 12 (v12 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev) (dx4 B) fixed
def v28 (B n : Nat) := (if n=0 then 17408 else 18624)+96*B
def dx28 (B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9aaaaaaaaaaaaa566aaaaaaaaaa55555aaaaaaa80000000000 28 (v28 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev) (dx12 B) fixed
def v60 (B n : Nat) := (if n=0 then 9216 else 9312)+48*B
def dx60 (B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa56aaaaaaaaaaaaaaaaaaaaaaaaa80000000000000 60 (v60 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev + draw 60 k (v60 B n) prev) (dx28 B) fixed
def v124 (B n : Nat) := (if n=0 then 5120 else 5120)+24*B
def dx124 (B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000 124 (v124 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev + draw 60 k (v60 B n) prev + draw 124 k (v124 B n) prev) (dx60 B) fixed
def v252 (B n : Nat) := (if n=0 then 3072 else 3072)+12*B
def dx252 (B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000 252 (v252 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev + draw 60 k (v60 B n) prev + draw 124 k (v124 B n) prev + draw 252 k (v252 B n) prev) (dx124 B) fixed
def v508 (B n : Nat) := (if n=0 then 1024 else 1024)+2*B
def dx508 (B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000000000000 508 (v508 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev + draw 60 k (v60 B n) prev + draw 124 k (v124 B n) prev + draw 252 k (v252 B n) prev + draw 508 k (v508 B n) prev) (dx252 B) fixed

def pay (B n : Nat) := dx508 B n 372

abbrev Grid := Array (Array Nat)

def cell (t : Grid) (n k : Nat) : Nat :=
  (t[n]?.getD #[])[k/4]?.getD 0

def fill (N code h : Nat) (v : Nat → Nat) (draws : Nat → Draw) (lower : Grid) : Grid :=
  (List.range (N+1)).foldl (fun (rows : Grid) n =>
    rows.push ((List.range 94).toArray.map fun j =>
      body code h v draws (cell lower) fixed n (cell rows (n-1)) (4*j))) #[]

def price (N : Nat) : Nat :=
  let B := 2^(64*N+32)
  let t4 : Grid := (List.range (N+1)).toArray.map fun n => Array.replicate 94 (fixed n)
  let t12 := fill N 0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555550000000 12 (v12 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev) t4
  let t28 := fill N 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9aaaaaaaaaaaaa566aaaaaaaaaa55555aaaaaaa80000000000 28 (v28 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev) t12
  let t60 := fill N 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa56aaaaaaaaaaaaaaaaaaaaaaaaa80000000000000 60 (v60 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev + draw 60 k (v60 B n) prev) t28
  let t124 := fill N 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000 124 (v124 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev + draw 60 k (v60 B n) prev + draw 124 k (v124 B n) prev) t60
  let t252 := fill N 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000 252 (v252 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev + draw 60 k (v60 B n) prev + draw 124 k (v124 B n) prev + draw 252 k (v252 B n) prev) t124
  let t508 := fill N 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000000000000 508 (v508 B) (fun n prev k => draw 4 k (v4 B n) prev + draw 12 k (v12 B n) prev + draw 28 k (v28 B n) prev + draw 60 k (v60 B n) prev + draw 124 k (v124 B n) prev + draw 252 k (v252 B n) prev + draw 508 k (v508 B n) prev) t252
  cell t508 N 372

def expected : Nat → Nat
  | 0 => eval% price 0
  | 1 => eval% price 1
  | 2 => eval% price 2
  | 3 => eval% price 3
  | 4 => eval% price 4
  | 5 => eval% price 5
  | 6 => eval% price 6
  | 7 => eval% price 7
  | 8 => eval% price 8
  | 9 => eval% price 9
  | 10 => eval% price 10
  | 11 => eval% price 11
  | 12 => eval% price 12
  | 13 => eval% price 13
  | 14 => eval% price 14
  | 15 => eval% price 15
  | 16 => eval% price 16
  | 17 => eval% price 17
  | 18 => eval% price 18
  | 19 => eval% price 19
  | 20 => eval% price 20
  | 21 => eval% price 21
  | 22 => eval% price 22
  | 23 => eval% price 23
  | 24 => eval% price 24
  | 25 => eval% price 25
  | 26 => eval% price 26
  | 27 => eval% price 27
  | 28 => eval% price 28
  | _ => 0
def bill (n : Nat) := pay 1 n < 2^(64*n+32) ∧ pay (2^(64*n+32)) n = expected n
theorem checked0 : bill 0 := by unfold bill;decide +kernel
theorem checked1 : bill 1 := by unfold bill;decide +kernel
theorem checked2 : bill 2 := by unfold bill;decide +kernel
theorem checked3 : bill 3 := by unfold bill;decide +kernel
theorem checked4 : bill 4 := by unfold bill;decide +kernel
theorem checked5 : bill 5 := by unfold bill;decide +kernel
theorem checked6 : bill 6 := by unfold bill;decide +kernel
theorem checked7 : bill 7 := by unfold bill;decide +kernel
theorem checked8 : bill 8 := by unfold bill;decide +kernel
theorem checked9 : bill 9 := by unfold bill;decide +kernel
theorem checked10 : bill 10 := by unfold bill;decide +kernel
theorem checked11 : bill 11 := by unfold bill;decide +kernel
theorem checked12 : bill 12 := by unfold bill;decide +kernel
theorem checked13 : bill 13 := by unfold bill;decide +kernel
theorem checked14 : bill 14 := by unfold bill;decide +kernel
theorem checked15 : bill 15 := by unfold bill;decide +kernel
theorem checked16 : bill 16 := by unfold bill;decide +kernel
theorem checked17 : bill 17 := by unfold bill;decide +kernel
theorem checked18 : bill 18 := by unfold bill;decide +kernel
theorem checked19 : bill 19 := by unfold bill;decide +kernel
theorem checked20 : bill 20 := by unfold bill;decide +kernel
theorem checked21 : bill 21 := by unfold bill;decide +kernel
theorem checked22 : bill 22 := by unfold bill;decide +kernel
theorem checked23 : bill 23 := by unfold bill;decide +kernel
theorem checked24 : bill 24 := by unfold bill;decide +kernel
theorem checked25 : bill 25 := by unfold bill;decide +kernel
theorem checked26 : bill 26 := by unfold bill;decide +kernel
theorem checked27 : bill 27 := by unfold bill;decide +kernel
theorem checked28 : bill 28 := by unfold bill;decide +kernel
#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
#print axioms checked4
#print axioms checked5
#print axioms checked6
#print axioms checked7
#print axioms checked8
#print axioms checked9
#print axioms checked10
#print axioms checked11
#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15
#print axioms checked16
#print axioms checked17
#print axioms checked18
#print axioms checked19
#print axioms checked20
#print axioms checked21
#print axioms checked22
#print axioms checked23
#print axioms checked24
#print axioms checked25
#print axioms checked26
#print axioms checked27
#print axioms checked28
end WarmMini.Tail
