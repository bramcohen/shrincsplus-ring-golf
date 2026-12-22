import Mathlib.Data.List.Sort
import Uniform2754LateWeightedCache

/-! Evaluate inclusion-exclusion using exact cached moments. The fallback
makes the definition valid even for a query outside the certificate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

def canonical (ms : List ℕ) := (ms.filter (· != 0)).insertionSort (· ≤ ·)

def lookupMoment (b : ℕ) (c : Tree) (ms : List ℕ) :=
  let xs := canonical ms
  match c.find (key xs) xs with
  | some v => wordCount b ^ (ms.length - xs.length) * v
  | none => exactMoment b ms

def quickCount (c : Tree) (b fail : ℕ) (ms : List ℕ) :=
  let required := ms.foldl (· ||| ·) 0
  let subsets := (List.range 16).filter fun d =>
    (d &&& required) == d && (d &&& fail) == 0
  (subsets.map fun d =>
    let size := ((List.range 4).filter (fun i => d.testBit i)).length
    (-1 : Int)^size * (lookupMoment b c (ms.map (· &&& (d ||| fail))) : Int)).sum

def quickPrice (c : Tree) (t : ℕ) (last : Bool) (ms : List ℕ) :=
  if ms.isEmpty then unit else
  let b := t/4
  let fail := if last then 2^(t%4) else 0
  ceilDiv ((quickCount c b fail ms).toNat * unit) (wordCount b ^ (ms.length+1))

def testPrice (c : Tree) (t : ℕ) (last : Bool) (ms : List ℕ) (v : ℕ) :=
  quickPrice c t last ms == v

def readPrice (c : Tree) (t : ℕ) (last : Bool) (ms : List ℕ) :=
  let xs := ms.insertionSort (· ≤ ·)
  match c.find (key xs) xs with
  | some v => v
  | none => rankPrice t last ms

end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
