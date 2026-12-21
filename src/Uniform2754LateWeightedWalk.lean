import Uniform2754LateExactPrefixFold

/-! The small rank certificate. Within a block, a run records consecutive
tests on the same full cohort. The credit is a product of 16-bit prices.
Evaluate the actual rank price only at the end of the block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

def base : Nat := 65536

def prices (b : Nat) : List Nat :=
  if b = 0 then [39173,33789,24682,5046,47472,44010,38530,27399,52080,49749,46328,40286]
  else if b = 1 then [38082,32148,22792,4118,47799,44658,39660,30819,52698,50757,47826,43434]
  else if b < 8 then [36971,30794,20701,2105,47051,43717,38463,29242,52067,50002,46971,42356]
  else [37102,30890,20574,2499,47425,44346,39613,31665,52532,50742,48196,44422]

def rate (b k run : Nat) : Nat := (prices b).getD ((k-1)*4+run) base
def inflation (b : Nat) : Nat := if b = 0 then 1003 else if b = 1 then 1011 else 1005

structure Node where
  marks : Marks := {}
  run : Nat := 0
  credit : Nat := 1
deriving Repr, DecidableEq

def Node.arrange (v : Node) : Node := {v with marks := v.marks.sort}

def Node.split (v : Node) (m : Marks) : Marks :=
  {m with retired := m.retired ++ v.marks.retired}

def Node.free (v : Node) (b d : Nat) (m : Marks) : List Node :=
  let w := v.split m
  let pay := v.credit * rate b 1 0
  let add := w.update 0 (2^d) .join
  [⟨w,0,v.credit*base⟩, ⟨w.update 0 (2^d) .leave,0,pay⟩, ⟨add,0,pay⟩] ++
    (if m.active.isEmpty then [⟨add,1,pay⟩] else [])

def Node.sizes (v : Node) : List Nat :=
  [1,2,3].filter fun k =>
    v.marks.active.length <= k && (v.run == 0 || v.marks.active.length == k)

def Node.extend (v : Node) (b d k : Nat) : List Node :=
  let m := v.marks.update k (2^d) .old
  let pay := v.credit * rate b k v.run
  [⟨m,0,pay⟩,⟨m,v.run+1,pay⟩]

def Node.next (v : Node) (b d : Nat) : List Node :=
  (splitMarks v.marks.active).flatMap (v.free b d) ++ v.sizes.flatMap (v.extend b d)

def Node.stop (v : Node) (d : Nat) : List Node :=
  ⟨v.marks,0,v.credit*base⟩ ::
    v.sizes.map fun k => ⟨v.marks.update k (2^d) .old,0,v.credit*base⟩

def layer (b : Nat) : Nat → List Node
  | 0 => [{}]
  | d+1 => (layer b d).flatMap fun v => (v.next b d).map Node.arrange

end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
