import Uniform2754ChainPrefixProofKernel
import Lean.Elab.Term
namespace Proposal2754
set_option maxHeartbeats 200000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 500000

namespace Memo
open _root_.Alias29.PairLite _root_.Alias29.FastRows
def totalAt (M : Nat) (G : Nat → Nat → Nat → Nat → Int) :=
  total (fun x => total (fun y => total (fun z => total (fun w =>
    let c := (M >>> (16*(x+10*y+100*z+1000*w))) % 65536
    if c=0 then 0 else (c:Int)*G x y z w) 10) 10) 10) 10
def countAt (X x y z w : Nat) :=
  if x*y*z*w = 0 then 0 else
  (X >>> (24*((x-1)+17*(y-1)+289*(z-1)+4913*(w-1)))) % 2^24
variable (X : Nat) (b : Nat) (v : Bool) (R : Nat)
def center (x y z w : Nat) :=
  let n := cap b+1
  (if n≤x then 8*(countAt X n n n n) else 0) + (if n≤y then 4*(countAt X x n n n) else 0) + (if n≤z then 2*(countAt X x y n n) else 0) + (if n≤w then 1*(countAt X x y z n) else 0) + 1*(countAt X x y z w)*R
def offer0 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤x then 16*radix b else 0) + ((if v then 0 else 32*(countAt X x n n n)) +
    ((if n≤y then 8*(countAt X n n n n) else 0) + ((if n≤z then 4*(countAt X n y n n) else 0) + ((if n≤w then 2*(countAt X n y z n) else 0) + (2*(countAt X n y z w)*R + 0)))))
def offer1 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤y then 16*radix b else 0) + ((if v then 0 else 32*(countAt X n y n n)) +
    ((if n≤z then 8*(countAt X n n n n) else 0) + ((if n≤w then 4*(countAt X n n z n) else 0) + (4*(countAt X n n z w)*R + 0))))
def offer2 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤z then 16*radix b else 0) + ((if v then 0 else 32*(countAt X n n z n)) +
    ((if n≤w then 8*(countAt X n n n n) else 0) + (8*(countAt X n n n w)*R + 0)))
def offer3 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤w then 16*radix b else 0) + ((if v then 0 else 32*(countAt X n n n w)) +
    (16*(countAt X n n n n)*R + 0))

def factorAt (lo : Bool) (p : Nat) := if lo then 0 else p
def reserve (m lo : Bool) (b p : Nat) :=
  if m then if lo then 0 else 128*radix b*(16*radix b+p) else 2
def power (n p : Nat) := if n=0 then 1 else p^n
variable (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask)

def calcTerm (x y z w : Nat) :=
  let s := starts u b
  let a := offer0 X b v R x y z w
  let c := offer1 X b v R x y z w
  let e := offer2 X b v R x y z w
  let f := offer3 X b v R x y z w
  let low := factorAt (decide (0<s)) a + factorAt (decide (1<s)) c
  let high := factorAt (decide (2<s)) e + factorAt (decide (3<s)) f
  let part := reserve (m 0) (decide (0<s)) b a * (reserve (m 1) (decide (1<s)) b c *
    (reserve (m 2) (decide (2<s)) b e * reserve (m 3) (decide (3<s)) b f))
  let h := roleCount m true
  let l := roleCount m false
  fall (n true) h * fall (n false) l *
    (power k (center X b R x y z w) * (power (n true-h) high * power (n false-l) low)) * part


variable (M : Nat)
def summed (u b : Nat) (n : Bool → Nat) (v : Bool) (R T L : Nat) (m d : Mask) :=
  totalAt M fun x y z w =>
    let a := calcOrient b d x y z w
    if a=0 then 0 else
      a * (calcTerm X u b 0 n v R m x y z w * series (T*center X b R x y z w) L:Nat)

def freeAt (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m : Mask) :=
  let t := cap b+1
  radix b * calcTerm X u b k n v R m t t t t

def gathered (u b : Nat) (n : Bool → Nat) (v : Bool) (R T L : Nat) (m d : Mask) :=
  if freeAt X u b 0 n v R m=0 then 0 else (summed X M u b n v R T L m d).toNat


def quoted (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i a c r out : Bool) (tag : Nat) :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  let g := fun v => gathered X M u b n v R T L m d
  if i || a || c || r then (if tag=2 then g false else 0)
  else if tag=0 then 4*g true else if tag=1 then 2*(g false-g true) else 0

def matrix (u b e l : Nat) (R T L : Nat) (i out : Bool) (tag : Nat) :=
  let n := fun a => if a then l else e
  let f := fun a c r => quoted X M u b n R T L i a c r out tag
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))


end Memo

elab "rateBlock " u:num b:num e:num l:num L:num i:num o:num t:num z:num : term => do
  let X := _root_.Alias29.FastRows.packed b.getNat
  let M := _root_.Alias29.FastEnd.projectAll b.getNat
  let cost := fun R T => Memo.matrix X M u.getNat b.getNat e.getNat l.getNat R T L.getNat
      (decide (i.getNat=1)) (decide (o.getNat=1)) t.getNat
  let R := cost 1 1 + 1
  let x := if z.getNat=0 then R else cost R (R^(L.getNat+e.getNat+l.getNat+1))
  return Lean.mkNatLit x

end Proposal2754
