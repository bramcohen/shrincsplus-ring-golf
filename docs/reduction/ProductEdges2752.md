# Regenerating the Product rank bank and proving exit support

Split the definitions preceding checkOneGroup in
Uniform2752FinalPProductRankCertDefs into Uniform2752ProductBasis
without its EBank import. Open Uniform2754.ChainDetailed.Product,
its RankCert and CellCommon namespaces, Uniform2754.ChainCompact and
Uniform2752ProductSupport. Reuse the exact coefficient definitions.
The construction takes a bank-independent prefix list. It therefore
cannot read a previously stored answer while constructing its own.

For each shape sh and m use accumCorners sh m 0 (8−m) once. Define
prefs sh role k m by the optRows expression of checkOneGroup at
outR=role, kIdx=k, targetM=m with these two basis towers. In
particular use pairPrefs directly for role zero, combineRolePoly 1
for role one, and mergeMaxPref on pairs (2,3) and (4,5) then on the
two results for role two. Keep the Option failure branch visible to
the checker. Never accept missing prefixes as a vacuous empty test.

```lean
def makeEdge (sh k m : Nat) (p : Nat × List Nat) : CompactEdge :=
  let a := p.1 >>> 4
  let b := p.1 &&& 15
  let sp := sigmaSplitSpec sh (k+m-a-b)
  let N := shapeRadix sh
  let D := 2048*N*(16*N)^k*(32768*N)^m*sp.2
  let top := fun c => ceilDiv (c <<< 60) D
  let c0 := slotWeightAt m p.2 sp 0
  let step := fun (st : Nat × List (Nat × Nat)) (i : Nat) =>
    let c := st.1 + slotWeightAt m p.2 sp (i+1)
    let w := top c - top st.1
    (c, if w = 0 then st.2 else (i,w)::st.2)
  let a20 := (List.range 20).foldl step (c0,[])
  ⟨a,b,top a20.1,top c0,a20.2.reverse⟩

theorem prefix_pay (D c prev paid : Nat) (hd : 0 < D)
    (ok : ceilDiv (prev <<< 60) D ≤ paid) :
    (prev+c) <<< 60 ≤ D * (paid +
      (ceilDiv ((prev+c) <<< 60) D - ceilDiv (prev <<< 60) D))

def group (sh role k m : Nat) :=
  (((prefs sh role k m).getD []).map (makeEdge sh k m)).filter
    fun e => decide (e.a + e.b ≤ k+m)

theorem group_exit (sh role k m : Nat) (e : CompactEdge)
    (he : e ∈ group sh role k m) : e.a+e.b ≤ k+m

def leaf (idx : Nat) :=
  if idx < 675 then group (shapeFromCompactIdx5 (idx/135)) (idx/45%3) (idx/5%9) (idx%5)
  else []

def bank := EdgeBank.build leaf 10 0 1

theorem read_bank (f : Nat → List CompactEdge) (d base stride i : Nat)
    (h : i < 2^d) :
    (EdgeBank.build f d base stride).get i = f (base+i*stride)

theorem edge_exit (sh role k m : Nat) (hr : role < 3) (hk : k ≤ 8)
    (hm : m ≤ 4) (e : CompactEdge) (he : e ∈ bank.get (groupIdx sh role k m)) :
    e.a+e.b ≤ k+m

theorem next_supported (q j : Nat) (s : Mix.State) (t l w sh role : Nat)
    (parent : Supported q j s) (step : j < 11)
    (fresh : l ≤ s.h) (cap : s.k+s.x+s.y+s.h+t ≤ min q 9)
    (live : s.k+t+l ≤ 8) (small : t+l ≤ 4)
    (hw : endpoint q j s t l w) (hr : role < 3)
    (e : CompactEdge) (he : e ∈ bank.get (groupIdx sh role s.k (t+l))) :
    Supported q (j+1) (nextStateKXY s.k s.x s.y (t+l) w e)
```

Slot zero is flat. At every subsequent slot add the difference of
successive ceilings, omitting zero differences. For prefix_pay,
paid plus the truncated difference is at least the new ceiling by
natural arithmetic. Multiply by D and apply Packed.ceil_bound.
Rounding each individual slot would be a different price. The filter
ensures structural support even on a malformed source. Indeed a
member has the required bound by List.mem_filter. A malformed
source would still have to pass checkRowAgainstEdges on every
required row, including its own exit and slot-range tests.

For read_bank induct on depth generalizing the base, stride and
index. At zero i=0. At positive depth apply induction to i/2 and
double the stride, adding one old stride to the base in the odd
case. The address is unchanged since i=2⌊i/2⌋+i%2. The compact
shape index is below five. Thus groupIdx < 675 < 1024 and division
by five recovers k modulo nine, while the remainder gives m.
Apply group_exit. No inverse shape property is needed for this
support assertion. For next_supported use projected with these
exits and reassociate k+(t+l). The result applies to every stored
edge, including zero-price edges.

## Reproduction and boundaries

[ProductEdges2752.py](scripts/ProductEdges2752.py) regenerates
the signed corner profiles and all rank prefixes, rounds their
cumulatives and compares every packed natural in the previous bank
at cee444f0a. All 234 groups and 5,138 edges agree. There are 40,158
nonzero slots among 107,898 with no more than 15 per edge. Output
SHA256 5172e7e98fb1481151dd8044bd97fe3e04c6dd6d63bca5276c5b38f304c19513.
This is an exact numerical check at zero premium. This support proof
does not alone prove the rank probability inequality. Use the same
generated bank in the slice checker and cell consumers. Retain the
independent rank bridge and require successful checks of all 21
slices before claiming the physical comparison.
