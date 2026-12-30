import Uniform2754Host

/-! Diagnostic only. Shrink2752.md, Load candidate with seven lanes. -/
namespace Alias29.Integer.ShrinkLoad2752
set_option autoImplicit false
set_option maxHeartbeats 20000000

def audit (q : Nat) : IO Unit := do
  let t ← IO.monoMsNow
  let v := buildCache 16 q
  let mut count := 0
  let mut checksum := 0
  let mut seen := Array.replicate 21296 false
  for j in [1:11] do
    for key in Recover.Suggest.keys q j do
      let (k,x,y,z,tx,ty,tz) :=
        (key%32,key/32%32,key/1024%32,key/32768%32,key/1048576%2,key/2097152%2,key/4194304%2)
      let a := address (k+x) y z ty tz (bucket j)
      if tagKey k x y z tx ty tz != key || v[a]!.size != 7 then
        throw (IO.userError "wrong key or missing row")
      if recover a != (k+x,y,z,ty,tz,bucket j) then throw (IO.userError "collision")
      if !seen[a]! then
        seen := seen.set! a true
      let read := reader v 16 q j (k+x) y z ty tz
      for i in [:7] do
        for c in [:7-i] do
          checksum := checksum + read i c
      count := count+1
  let ms := (← IO.monoMsNow)-t
  let mut bad := 0
  for key in [:21296] do
    let (r,y,z,ty,tz,b) := recover key
    if seen[key]! != (v[key]!.size == 7) then throw (IO.userError "wrong domain")
    if seen[key]! then
      let j := b+2
      let w := poly (q-r-y-z) y z ty tz (num 16 j) (den 16 j)
      for a in [:7] do
        for c in [:7-a] do
          if coef w a c != takeLane v[key]![a]! c then bad := bad+1
  unless count == 40700 && (seen.filter id).size == 2794 && bad == 0 do
    throw (IO.userError "coefficient audit failed")
  IO.println (q,count,(seen.filter id).size,checksum,bad,ms,(← IO.monoMsNow)-t)

#eval do
  for q in [16:22] do audit q

end Alias29.Integer.ShrinkLoad2752
