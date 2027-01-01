import ShrinkGather2752

namespace Alias29.PairLite
open FastRows

/-- Share the two closed inputs during candidate evaluation. The packet proofs
    still decide agrees with the original get. -/
def gatherWithTables (u b e l p q : Nat) : TagQuad :=
  let countAt (x y z w : Nat) :=
    if x*y*z*w = 0 then 0 else
    let limb := (p >>> (6936*((z-1)+17*(w-1)))) % (2^6936)
    (limb >>> (24*((x-1)+17*(y-1)))) % FastRows.R
  let massAt (x y z w : Nat) :=
    let limb := (q >>> (1600*(z+10*w))) % (2^1600)
    (limb >>> (16*(x+10*y))) % 65536
  let costAt (G : Nat → Nat → Nat → Nat → Int) :=
    total (fun x => total (fun y => total (fun z => total (fun w =>
      let c := massAt x y z w
      if c=0 then 0 else (c:Int)*G x y z w) 10) 10) 10) 10
  let centerAt (R : Nat) (x y z w : Nat) :=
    let n := cap b+1
    (if n≤x then 8*(countAt n n n n) else 0) + (if n≤y then 4*(countAt x n n n) else 0) + (if n≤z then 2*(countAt x y n n) else 0) + (if n≤w then 1*(countAt x y z n) else 0) + 1*(countAt x y z w)*R
  let offer0At (v : Bool) (R : Nat) (x y z w : Nat) :=
    let n := cap b+1
    (if n≤x then 16*radix b else 0) + ((if v then 0 else 32*(countAt x n n n)) +
      ((if n≤y then 8*(countAt n n n n) else 0) + ((if n≤z then 4*(countAt n y n n) else 0) + ((if n≤w then 2*(countAt n y z n) else 0) + (2*(countAt n y z w)*R + 0)))))
  let offer1At (v : Bool) (R : Nat) (x y z w : Nat) :=
    let n := cap b+1
    (if n≤y then 16*radix b else 0) + ((if v then 0 else 32*(countAt n y n n)) +
      ((if n≤z then 8*(countAt n n n n) else 0) + ((if n≤w then 4*(countAt n n z n) else 0) + (4*(countAt n n z w)*R + 0))))
  let offer2At (v : Bool) (R : Nat) (x y z w : Nat) :=
    let n := cap b+1
    (if n≤z then 16*radix b else 0) + ((if v then 0 else 32*(countAt n n z n)) +
      ((if n≤w then 8*(countAt n n n n) else 0) + (8*(countAt n n n w)*R + 0)))
  let offer3At (v : Bool) (R : Nat) (x y z w : Nat) :=
    let n := cap b+1
    (if n≤w then 16*radix b else 0) + ((if v then 0 else 32*(countAt n n n w)) +
      (16*(countAt n n n n)*R + 0))
  let termAt (k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m : Mask) (x y z w : Nat) :=
    let s := starts u b
    let a := offer0At v R x y z w
    let c := offer1At v R x y z w
    let e := offer2At v R x y z w
    let f := offer3At v R x y z w
    let low := factorAt (decide (0<s)) a + factorAt (decide (1<s)) c
    let high := factorAt (decide (2<s)) e + factorAt (decide (3<s)) f
    let part := reserve (m 0) (decide (0<s)) b a * (reserve (m 1) (decide (1<s)) b c *
      (reserve (m 2) (decide (2<s)) b e * reserve (m 3) (decide (3<s)) b f))
    let h := roleCount m true
    let l := roleCount m false
    fall (n true) h * fall (n false) l *
      (power k (centerAt R x y z w) * (power (n true-h) high * power (n false-l) low)) * part
  let summedAt (n : Bool → Nat) (v : Bool) (R T L : Nat) (m d : Mask) :=
    costAt fun x y z w =>
      let a := calcOrient b d x y z w
      if a=0 then 0 else
        a * (termAt 0 n v R m x y z w * series (T*centerAt R x y z w) L:Nat)

  let freeValue (k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m : Mask) :=
    let t := cap b+1
    radix b * termAt k n v R m t t t t

  let gatheredAt (n : Bool → Nat) (v : Bool) (R T L : Nat) (m d : Mask) :=
    if freeValue 0 n v R m=0 then 0 else (summedAt n v R T L m d).toNat

  let quotedAt (n : Bool → Nat) (R T L : Nat) (i a c r out : Bool) (tag : Nat) :=
    let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
    let d : Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
    let g := fun v => gatheredAt n v R T L m d
    if i || a || c || r then (if tag=2 then g false + g true else 0)
    else if tag=0 then 8*g true else if tag=1 then 4*(g false-g true) else 0

  let matrixAt (R T L : Nat) (i out : Bool) (tag : Nat) :=
    let n := fun (a : Bool) => if a then l else e
    let f := fun a c r => quotedAt n R T L i a c r out tag
    f true true true + f true true false + (f true false true + f true false false) +
      (f false true true + f false true false + (f false false true + f false false false))
  let t := fun i o =>
    let f := matrixAt (2^160) (2^1120) (6-e-l) i o
    (f 0, f 1, f 2)
  (t false false, t false true, t true false, t true true)

def gatherCached (u b e l : Nat) : TagQuad :=
  gatherWithTables u b e l (FastRows.packed b) (FastEnd.projectAll b)

end Alias29.PairLite
