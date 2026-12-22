import Uniform2754ChainFootprintPortFields
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Proposal
open _root_.Alias29 FastRows
set_option linter.unusedVariables false
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

/-! These definitions only propose numerals. The checker recomputes the
    signed image with the original rank evaluator and verifies the budget. -/
abbrev Count := ℕ → ℕ → ℕ → ℕ → ℕ

def tables (b : ℕ) : Array ℕ × List Quad := Id.run do
  let n := cap b+1
  let mut a := Array.replicate 10000 0
  let mut c := Array.replicate 10000 0
  let mut code := lookup b
  for _ in [0:radix b] do
    let v := code % 65536
    code := code >>> 16
    let x := Alphabet.digit v 0
    let y := Alphabet.digit v 1
    let z := Alphabet.digit v 2
    let w := Alphabet.digit v 3
    let h := 1111+x+10*y+100*z+1000*w
    a := a.modify h (·+1)
    for u in [x,n] do
      for v in [y,n] do
        for r in [z,n] do
          for s in [w,n] do
            c := c.modify (u+10*v+100*r+1000*s) (·+1)
  for p in [1,10,100,1000] do
    for j in [p:10000] do
      if j/p%10 ≠ 0 then
        let q := a.getD (j-p) 0
        a := a.modify j (·+q)
  let mut xs := []
  for j in [0:10000] do
    let m := c.getD j 0
    if m ≠ 0 then xs := (m,j%10,j/10%10,j/100%10,j/1000)::xs
  return (a,xs)

variable (b : Nat) (v : Bool) (R : Nat)
def center (cnt : Count) (x y z w : Nat) :=
  let n := cap b+1
  (if n≤x then 8*(cnt n n n n) else 0) + (if n≤y then 4*(cnt x n n n) else 0) + (if n≤z then 2*(cnt x y n n) else 0) + (if n≤w then 1*(cnt x y z n) else 0) + 1*(cnt x y z w)*R
def offer0 (cnt : Count) (x y z w : Nat) :=
  let n := cap b+1
  (if n≤x then 16*radix b else 0) + ((if v then 0 else 32*(cnt x n n n)) +
    ((if n≤y then 8*(cnt n n n n) else 0) + ((if n≤z then 4*(cnt n y n n) else 0) + ((if n≤w then 2*(cnt n y z n) else 0) + (2*(cnt n y z w)*R + 0)))))
def offer1 (cnt : Count) (x y z w : Nat) :=
  let n := cap b+1
  (if n≤y then 16*radix b else 0) + ((if v then 0 else 32*(cnt n y n n)) +
    ((if n≤z then 8*(cnt n n n n) else 0) + ((if n≤w then 4*(cnt n n z n) else 0) + (4*(cnt n n z w)*R + 0))))
def offer2 (cnt : Count) (x y z w : Nat) :=
  let n := cap b+1
  (if n≤z then 16*radix b else 0) + ((if v then 0 else 32*(cnt n n z n)) +
    ((if n≤w then 8*(cnt n n n n) else 0) + (8*(cnt n n n w)*R + 0)))
def offer3 (cnt : Count) (x y z w : Nat) :=
  let n := cap b+1
  (if n≤w then 16*radix b else 0) + ((if v then 0 else 32*(cnt n n n w)) +
    (16*(cnt n n n n)*R + 0))


structure Point where
  m : ℕ
  z₀ : Bool → Bool → ℤ
  a : Bool → ℤ
  b : Bool → ℤ
  c : Bool → ℤ
  center : ℕ
  plain : ℕ
  thin : ℕ

def prepare (N u b w : ℕ) : List Point :=
  let R := 2^w
  let T := R^(N+1)
  let (a,xs) := tables b
  let cnt := fun x y z w => a.getD (x+10*y+100*z+1000*w) 0
  let n := PairLite.starts u b
  xs.map fun (m,x,y,z,t) =>
    let p := offer0 b false R cnt x y z t
    let q := offer1 b false R cnt x y z t
    let r := offer2 b false R cnt x y z t
    let s := offer3 b false R cnt x y z t
    let total := fun p q r s =>
      (if 0<n then 0 else p) + (if 1<n then 0 else q) +
      (if 2<n then 0 else r) + (if 3<n then 0 else s)
    { m
      z₀ := fun i o => Gather.axis b o t * fee u b 0 p i
      a := fun a => Gather.axis b a x * fee u b 1 q a
      b := fun a => Gather.axis b a y * fee u b 2 r a
      c := fun a => Gather.axis b a z * fee u b 3 s a
      center := T*center b R cnt x y z t
      plain := total p q r s
      thin := total (offer0 b true R cnt x y z t) (offer1 b true R cnt x y z t)
        (offer2 b true R cnt x y z t) (offer3 b true R cnt x y z t) }

def make (N d : ℕ) (i o : Bool) (xs : List Point) : ℕ :=
  (xs.foldl (fun (sum : ℤ) p =>
    let Z := p.z₀ i o
    if Z=0 then sum else
    let F := fun (v : Bool) j => (remaining d (if v then p.thin else p.plain) j : ℤ)
    let t := Gather.expand i Z p.a p.b p.c F
    if t=0 then sum else sum + p.m*t*geom p.center (N-d)) 0).toNat

abbrev Words := ℕ × ℕ × ℕ × ℕ

def group (N d : ℕ) (p : List Point) : Words :=
  (make N d false false p,make N d false true p,make N d true false p,make N d true true p)

def batch (N u b w first : ℕ) : List Words :=
  let p := prepare N u b w
  (List.range (N+1-first)).map fun j => group N (first+j) p

def entry (v : List Words) (j : ℕ) (i o : Bool) :=
  let row := v.getD j (0,0,0,0)
  if i then (if o then row.2.2.2 else row.2.2.1)
  else if o then row.2.1 else row.1

abbrev Correct (N u b w first : ℕ) (v : List Words) (j : ℕ) :=
  ∀ i o : Bool, budget u b (first+j) (N-(first+j)) i < 2^w ∧
    image N u b (first+j) w i o = entry v j i o

def cache (N w first : ℕ) (v : List Words) : Sparse.Port.Cache :=
  fun d i o => if first ≤ d ∧ d ≤ N then
    some (Sparse.Port.fields N w (entry v (d-first) i o)) else none

theorem valid {A : Deck} {N u b w first : ℕ} {v : List Words} (h : Images A N u b)
    (ok : ∀ j : Fin (N+1-first), Correct N u b w first v j.val) :
    Sparse.Port.Valid A N (cache N w first v) := by
  intro d i o g hit
  rw [cache] at hit
  split at hit
  · rename_i limits
    cases hit
    have pair := ok ⟨d-first,by omega⟩ i o
    dsimp only at pair
    rw [show first+(d-first) = d by omega] at pair
    exact h.hit pair.1 pair.2
  · cases hit

#print axioms valid

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Proposal
