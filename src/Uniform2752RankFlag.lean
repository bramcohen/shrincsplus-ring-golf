import Mathlib.Data.Nat.Factorial.Basic
import Uniform2752LawRebuild
import Alias29Alphabet

namespace Uniform2752RankFlag
set_option autoImplicit false

def sparse (xs : List Nat) := xs.foldr (fun b a => b+65536*a) 0

theorem count_mod (xs : List Nat) :
    sparse xs % 65535 = xs.sum % 65535 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons]
    change (x+65536*sparse xs)%65535 = (x+xs.sum)%65535
    rw [Nat.add_mod, Nat.mul_mod, show 65536 % 65535 = 1 by decide, Nat.one_mul,
      ih, Nat.mod_mod, ← Nat.add_mod]

theorem count (xs : List Nat) (h : xs.sum < 65535) :
    sparse xs % 65535 = xs.sum := by
  rw [count_mod, Nat.mod_eq_of_lt h]

theorem threshold (v d : Nat) (hv : v < 16) (hd : d < 16) :
    (15+v-d)/16%2 = if d < v then 1 else 0 := by
  split <;> omega

def book (k : Nat) : Nat × Nat :=
  match k with
  | 0 => (255,Alias29.Alphabet.top)
  | 1 => (255,Alias29.Alphabet.second)
  | 2 => (1445,Alias29.Alphabet.middle)
  | _ => (2025,Alias29.Alphabet.last)

def masks (A U : Nat) :=
  (Array.range 4).map fun j =>
    let D := (A >>> (4*j)) &&& (15*U)
    (Array.range 16).map fun v => (((15+v)*U-D) >>> 4) &&& U

def factors (F : Array (Array Nat)) (U missing x : Nat) :=
  (List.range 5).foldr (fun r acc =>
    let pair := (List.range (4-r)).foldl (fun (a : Nat × Nat) i =>
      let d := r+i
      if (missing >>> d)%2 = 1 then
        let v := (x >>> (4*d))%16
        (a.1 &&& ((F[d]?.getD #[])[v]?.getD 0), a.2)
      else (a.1, a.2+((a.1%65535) <<< (3+r-d)))) (U,0)
    pair.2 + ((pair.1%65535) <<< (16+r)) + (acc <<< 32)) 0

structure Profile where
  labels : List Nat := []
  data : Nat := 0
  indices : Nat := 0

def build (k missing : Nat) :=
  let (n,A) := book k
  let U := ((1 <<< (16*n))-1)/65535
  let F := masks A U
  (List.range n).foldl (fun (p : Profile) q =>
    let x := (A >>> (16*q))%65536
    let key := factors F U missing x
    let id := p.labels.idxOf key
    let fresh := id == p.labels.length
    let item := if fresh then 1+(key <<< 12) else 1
    { labels := if fresh then p.labels ++ [key] else p.labels
      data := p.data + (item <<< (172*id))
      indices := p.indices + (id <<< (12*q)) }) {}

def factor (x r : Nat) :=
  let u := x >>> (12+32*r)
  u%65536 + (((u >>> 16)%65536) <<< 800)

def polynomial (k : Nat) (forced : Option Nat) (c m : Nat) (p : Profile) :=
  (List.range p.labels.length).foldl (fun acc i =>
    let x := p.data >>> (172*i)
    let free := if k = 0 then 0 else
      (if k = 1 then 0 else factor x 1 + factor x 2) + factor x 3 + factor x 4
    let req := match forced with
      | none => 1
      | some r => factor x (r+1)
    acc + x%4096 * (factor x 0)^c * free^m * req) 0

def table (k : Nat) (forced : Option Nat) :=
  let profiles := (Array.range 16).map (build k)
  let N := (book k).1
  let H := if k = 0 then 19 else 13
  let d := forced.isSome.toNat
  let M := if k = 0 then 1 else 15-d
  fun i : Nat =>
    let c := i/M
    let m := i%M
    let w := max 8 (62-3*c-2*m)+8
    let den := N*(16*N)^(c+m+d)*4096^m*Nat.factorial m
    Uniform2752LawRebuild.leaf (profiles.map (polynomial k forced c m)) den H w

#print axioms count_mod
#print axioms count
#print axioms threshold
end Uniform2752RankFlag
