import Uniform2754ChainRadiusProofJointPropose22
namespace RadiusMini.Extended
open WarmMini WarmMini.Tail RadiusMini.Propose
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def repack (x : Nat) : Nat :=
  let a := x % (2^928)
  let b := (x >>> 928) % (2^928)
  let c := (x >>> (928*15)) % (2^928)
  let d := (x >>> (928*16)) % (2^928)
  a+(b <<< 1440)+(c <<< (1440*23))+(d <<< (1440*24))

def expanded (slot : Nat) (big regular : Bool) : Array Op × Nat :=
  let (xs,v) := schedule slot big regular
  (xs.map (fun x => { x with cost := fun n => repack (x.cost n) }),v)
partial def largeCompute (ops : Array Op) (d n k : Nat) : StateM Cache Nat := do
  if k=0 || d=0 then return if n=0 then 1 else 0
  let key := (d*24+n)*512+k
  if let some value := (← get)[key]? then return value
  let op := ops[d-1]!
  let mode := (op.code >>> (2*(k-1)))%4
  let mut sum := 0
  if mode=1 then
    if n>0 then
      for j in [0:d] do
        let a := ops[j]!
        let child ← largeCompute ops d (n-1) (k-a.step)
        sum := sum + draw a.step k (a.cost (n-1)) (fun _ => child)
  else if mode=2 then
    sum ← largeCompute ops (d-1) n k
    for i in [1:min n ((k+op.step-1)/op.step)+1] do
      let child ← largeCompute ops (d-1) (n-i) (k-i*op.step)
      sum := sum + ((coeff^i+fact i-1)/fact i)*factor op.cost i n*child
  else
    sum := if n=0 then 1 else 0
  modify fun c => c.insert key sum
  return sum

def largeStock (slot : Nat) (big regular : Bool) : Array Nat :=
  let (ops,k) := expanded slot big regular
  ((Array.range 23).mapM (fun n => largeCompute ops ops.size n k)).run' {}

def largeLayer (slot : Nat) (big : Bool) (xs : Array Nat) : Array Nat :=
  let regular := largeStock slot big true
  let final := largeStock slot big false
  (Array.range 23).map fun n =>
    final[n]! * xs[0]! + ((List.range n).map fun j => regular[j]! * xs[n-j]!).sum

def largeForecast (m : Nat) (big : Bool) : Array Nat := Id.run do
  let mut x := (Array.range 23).map fun i => if i=0 then 1 else 0
  for i in [0:4] do
    if m.testBit (3-i) then x := largeLayer (3-i) big x
  return x

elab "terminalLongWords " m:num : term => do
  let hi := largeForecast m.getNat true
  let xs := (List.range 23).map fun i => Lean.mkNatLit (hi[i]!)
  return ← Lean.Meta.mkListLit (Lean.mkConst `Nat) xs
end RadiusMini.Extended
