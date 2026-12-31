"""Emit a small standalone arithmetic timing fixture. No project imports."""
s='''set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def nine (a b t l r : Nat) := a*l+b*r+t*max l r

def six (a b t l r : Nat) :=
  if l = r then (a+b+t)*l
  else if l < r then a*l+(b+t)*r
  else (a+t)*l+b*r

def bench (pay : Nat → Nat → Nat → Nat → Nat → Nat) (seed : Nat) :=
  (List.range 512).foldl (fun total i =>
    let n := seed+i
    let x := 2^825+n
    let y := 2^695+3*n
    let z := 2^740+5*n
    let a := 2^218+n%7
    let b := 2^218+n%11
    total + pay x y z a b) 0 % 1000000007

'''
for seed in range(3, 9):
    v = sum(((1 << 825)+n)*((1 << 218)+n%7)
            + ((1 << 695)+3*n)*((1 << 218)+n%11)
            + ((1 << 740)+5*n)*((1 << 218)+max(n%7, n%11))
            for n in range(seed, seed+512)) % 1000000007
    for method in (['nine', 'six'] if seed%2 else ['six', 'nine']):
        s += f'#time example : bench {method} {seed} = {v} := by decide +kernel\n'
print(s, end='')
