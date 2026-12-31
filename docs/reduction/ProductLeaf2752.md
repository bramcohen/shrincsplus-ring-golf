# One compact fee vector for the entire Product guard bank

Use Uniform2752FinalPProductCellCommon, opening
Uniform2754.ChainDetailed.Product.CellCommon. The original address
per load reserves 4096 leaves of which at most 2205 are active.
A table of 985 **possible** addresses suffices to rebuild exactly
the same bank. This is a leaf count before caching, separate from
the state count in [Guard](ProductGuard2752.md).

```lean
def address (k t r : Nat) :=
  if k = 0 then t else if k < 4 then
    5 + ((k-1)*5+t)*49+r
  else 740+(k-4)*49+r

def value (q a : Nat) :=
  if a < 5 then computeGuardFee q 0 a 0
  else if a < 740 then
    let b := a-5
    computeGuardFee q (b/245+1) (b/49%5) (b%49)
  else computeGuardFee q ((a-740)/49+4) 0 ((a-740)%49)

theorem value_eq (q k t r : Nat) (ht : t < 5) (hr : r < 49) :
    value q (address k t r) = computeGuardFee q k t r

def vector (q : Nat) := ((List.range 985).map (value q)).toArray

def expand (q : Nat) (A : Array Nat) (idx : Nat) :=
  if idx ≥ (min q 8 + 1) * 245 then 0
  else A[address (idx/49/5) (idx/49%5) (idx%49)]?.getD 0

theorem expand_eq (q : Nat) : expand q (vector q) = guardFeeLeaf q

theorem bank_eq (q : Nat) :
    NatBank.build (expand q (vector q)) 12 0 1 = buildGuardFeeBank q
```

At k=0 the threshold branch always takes the mean so the lane is
irrelevant. For k=1,2,3 keep all 735 combinations. Subtracting five
and taking quotient by 245 recovers k−1, the quotient by 49 modulo
five recovers t and the remainder recovers r. At k≥4 write k=n+4.
By the defining patterns guardMean is (1,1) and guardHist is none.
Thus t may be fixed to zero. This case uses 245 addresses for k up
to eight. The identity value_eq holds even beyond this range.

In expand_eq the original cutoff handles every inactive index.
Otherwise k≤8 so the address is below 985. Optional indexing in
the mapped range gives the corresponding value, hence the desired
leaf by value_eq. Rewriting the whole function proves bank_eq
without a proof per subtree. Use this equality under any existing
bank consumer, including orders of evaluation that touch inactive
indices. A caller that only needs individual guard reads can read
the compact vector after establishing the same bound. All payments
remain unchanged. The construction avoids literal bank proofs if
the downstream checker uses the generated expression directly.
The effect on reduction time is unmeasured.
