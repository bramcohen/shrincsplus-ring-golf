import Uniform2754ChainWarmProofMiniLate
import Mathlib.Tactic.Eval
namespace WarmMini.Tail
set_option maxHeartbeats 150000000
namespace Trial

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
end Trial
theorem expected_eq : (List.range 29).map Trial.expected =
    (List.range 29).map expected := rfl
#print axioms expected_eq
end WarmMini.Tail
