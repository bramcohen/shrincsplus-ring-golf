import RootSampling
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Offer
open ShrincsGolfCandidate.CodeW Placement.Decode
open RootPrice
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
abbrev N := BitVec 129
abbrev Pair := N × N
structure Table where
 seed : ℕ → N
 hash : ℕ → ℕ → ℕ → ℕ → N → N
 join : ℕ → ℕ → ℕ → Pair → N
def chain (f : ℕ → N → N) (s : ℕ) (n : ℕ) (x : N) : N :=
 match n with
 | 0 => x
 | m+1 => chain f (s+1) m (f s x)
def save (f : ℕ → N → N) (c : Choice) (k d : ℕ) (x : N) : Pair :=
 let e := c.digit k d
 let mid := chain f 0 (cap k d - e) x
 (chain f (cap k d - e) e mid, mid)
abbrev Level := ℕ × ℕ
def levels (U : ℕ) : List Level :=
 (List.range 15).flatMap fun r => (List.range (width U r)).map fun d => (r,d)
def down (U : ℕ) (a : Level) (x b : ℕ) :=
 if a.1 = 14 then 2*x+b else step U a.1 a.2 x b
def adjacent (U : ℕ) (c : Choice) (a : Level) :=
 if a.1 = 14 then
  (2^(a.2+1))*ownerAt U c 14 + ((c.leaf 14 / 2^(1-a.2)) ^^^ 1)
 else RootPrice.sib U c a.1 a.2
def guardAt (T : Table) (c : Choice) (x : ℕ) :=
 save (T.hash 14 2 x) c 14 2 (T.seed x)
def edge (T : Table) (U : ℕ) (c : Choice) (a : Level) (below : ℕ → Pair) (x : ℕ) :=
 let start := if a = (14,1) then (guardAt T c x).1 else T.join a.1 a.2 x (below x)
 save (T.hash a.1 a.2 x) c (code U a.1) a.2 start
def build (T : Table) (U : ℕ) (c : Choice) : List Level → (ℕ → Pair) × List N
 | [] => (fun _ => (0,0), [])
 | a :: rest =>
   let b := build T U c rest
   let e := edge T U c a b.1
   (fun x => ((e (down U a x 0)).1,(e (down U a x 1)).1),
     (e (adjacent U c a)).2 :: b.2)
def tops (T : Table) (U : ℕ) (c : Choice) :=
 (List.range U).map (build T U c (levels U)).1
def opening (T : Table) (U : ℕ) (c : Choice) :=
 ((guardAt T c (4*ownerAt U c 14 + c.leaf 14)).2, (build T U c (levels U)).2)
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Offer
