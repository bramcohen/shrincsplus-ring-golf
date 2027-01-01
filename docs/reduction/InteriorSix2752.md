# Fewer products per Interior entry

This local change also works outside the shared prefix, even if the
two comparisons give opposite answers. In Uniform2752InteriorBandValue,

```lean
def payMax (a b t l r : Nat) :=
  if l = r then (a+b+t)*l
  else if l < r then a*l+(b+t)*r
  else (a+t)*l+b*r

def advSix (left right : Vec) (row : List Entry) : Nat × Nat :=
  row.foldl (fun acc e =>
    let l := at0 left e.h
    let r := at0 right e.h
    let fresh := payMax e.x e.y e.z l.1 r.1
    (acc.1 + payMax e.a e.b e.t l.1 r.1 + fresh,
     acc.2 + payMax e.a e.b e.t l.2 r.2 + fresh)) (0,0)

theorem payMax_eq (a b t l r : Nat) :
    payMax a b t l r = a*l+b*r+t*max l r

theorem advSix_eq (left right : Vec) (row : List Entry) :
    advSix left right row = advRow left right row
```

When the children agree factor their common value. Otherwise move the
coefficient of the maximum onto the larger child by distributivity.
Do this separately for both pairs, sharing fresh. Substitute the
three identities inside the fold and reassociate additions. This
is an exact natural equality before all rounding, with zero Δ μG.

## Work model

Run `python3 -I -B docs/reduction/scripts/InteriorSix2752.py`.
Use the same dense counters as InteriorPool2752. For an m-bit flag
domain check just the m·2^(m−1) directed single-bit inclusions,
zero at m=0. Every inclusion factors into these steps. At an injected
vector check both components at each count, and at an operator check
six coefficients per dense entry. Initialize each top accumulator
from one injected vector and add the other injections. Below the
top add each injection once. This gives 811,024 source comparisons,
2,153,280 coefficient comparisons and 578,972 scalar source additions.
These counts assume the common prefix matrix is constructed once
from the unchanged prefix inputs, without comparing duplicate copies.

There are 38,008,668 dense visits after sharing. At most six products
per visit plus 8,083,270 mixing products give 236,135,278 against
391,919,734 originally. The 155,784,456 difference includes the
41,758,452 prefix savings. This omits sparsity, branching, additions,
comparison costs, matrix generation and proof overhead. No kernel
time is inferred. Ties may save additional products.

Add argument 22 for the unpooled strict pilot, all 236 selected
cases of width 16 at that load. Every resulting advance agreed
entry by entry with Fold.advance. Of 2,741,316 individual max terms
325,257 had equal child values. Counting only products with both
factors nonzero, the reduction was 3,930,998 to 3,232,952 (17.76%).
This sample includes no savings from prefix pooling.

For the CPU comparison use `--clock 22 22 22`. Each pass alternates
which computation goes first on successive advances. Each pair uses
the same operands and the comparison is outside the timed region.
There were 38,425 calls per implementation per pass. Measured process
CPU times in seconds for the reference were 0.972040, 0.975108 and
0.963675. The reduced version used 0.864186, 0.867656 and 0.857911.
The median difference was about 0.108 Python CPU seconds per pass.
The comparison excludes input preparation and all Lean work.

## Small kernel comparison

[InteriorTiming2752.py](scripts/InteriorTiming2752.py) emits 32 lines,
1249 UTF-8 bytes, SHA256
`9382dd1fa8c62bf25aed5386fa7c280829d888114b9df27bef1f8a3857dd4f2b`.
One standalone file ran under lean -M 8000 with a memory watchdog.
All twelve decide +kernel examples passed. For seeds 3 through 8,
alternating which formula ran first on 512 synthetic positive cells,
the three-product formula took 58, 59, 59, 57, 59, 53 ms and the
one-or-two-product formula took 64, 62, 66, 60, 60, 59 ms.
Medians were 58.5 and 61 ms respectively. Peak sampled RSS was
450052096 bytes and total wall time was 3.372 s. These measurements
include constructing the cells and reducing their sum modulo a prime.
There is no evidence here for a Lean speedup on the actual recurrence.
