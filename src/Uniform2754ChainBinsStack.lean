import Uniform2754ChainBinsBatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Packed.Dense
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def stack (n : ℕ) (rows : List (List ℤ)) :=
  vec n (fun i => (rows.map fun row => row.getD i 0).sum)

theorem stackEq (n : ℕ) (f : ℕ → List ℤ) (d : ℕ) :
    sumVec n f d = stack n ((List.range d).map f) := by
  apply congrVec
  intro i _
  rw [List.map_map]
  induction d with
  | zero => simp [isum]
  | succ d ih => rw [isum,ih,List.range_succ];simp

theorem stackBand (u b n x : ℕ) :
    band u b n x = stack n ((List.range (Paths.cap b+2)).map (page u b n x)) := by
  rw [bandEq,stackEq]

theorem stackWhole (u b n : ℕ) :
    whole u b n = stack n ((List.range (Paths.cap b+2)).map (band u b n)) := by
  rw [wholeEq,stackEq]

theorem pairPage {u b n x y d : ℕ} {a c : List ℤ}
    (hd : d ≤ Paths.cap b + 2)
    (h : chunk u b n x y 0 d = a)
    (h' : chunk u b n x y d (Paths.cap b+2-d) = c) :
    page u b n x y = add n a c := by
  rw [pageEq _ _ _ _ _ d hd,h,h']

theorem mergePage {u b n x y d : ℕ} {a c v : List ℤ}
    (hd : d ≤ Paths.cap b + 2)
    (h : chunk u b n x y 0 d = a)
    (h' : chunk u b n x y d (Paths.cap b+2-d) = c)
    (sum : add n a c = v) : page u b n x y = v := (pairPage hd h h').trans sum

#print axioms stackWhole
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
