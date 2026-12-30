# Level induction for the three concrete upper trees

Work with Models from SignLogUpperModelParts2752. The induction stores
a name and its proof together over a range of offsets at one depth.

```lean
structure Band (l : Layer) (d m lo hi : ℕ) {s : UpperModel.Shape}
    {dec : Ans → Label} (K : UpperModel.Kit s dec) where
  name : ∀ j, lo ≤ j → j < hi → UpperModel.AtPos K.Port m j
  ok : ∀ j (u : lo ≤ j) (v : j < hi),
    Models l (2^d+j) K (name j u v).run
```

A parent band on [lo,hi) has children at depth d+1, rank m, and itself
rank m+1. Require 2j and 2j+1 to lie in the respective child intervals.
Use combine on their names. Apply models_square or models_charged using
2·(2^d+j) = 2^(d+1)+2j and its successor. For each band it suffices
to check the following small arithmetic assertions.

* 1 ≤ d < height, d+1+m = height, lo ≤ hi ≤ 2^d,
  2^d + hi ≤ count/2, and the physical schedule over this interval
  equals the claimed modulus and capacity. These imply JoinPlace and
  both Fin bounds. Use a finite interval check of the schedule or
  simplify the schedule comparisons by the endpoint inequalities.
* Each charged width is positive and each modulus is in [1,512].
  At fixed levels the new width equals the old width. At the two
  enlarged levels the given new width is used instead.

Upgrade preserves both fields. At equal child bands [2lo,2hi) use
the same construction twice. At mixed levels only the two inclusions
are needed. Each band describes arbitrary successful evaluations,
including calls which have fewer outputs than the new width.

## Offsets, depths and capacities

At HT0 and HT2 begin at depth 9 with offsets [0,512), rank zero,
capacity eight, leaf index j. HT0 uses plain and HT2 deep 8. Form
depth 8 with square 64 and upgrade, then halve the offset bound at
each depth through depth 1. The capacities in order from depth 7
to 1 are 74,129,293,448,1214,2540,11800 at HT0 and
105,135,293,458,1237,2482,10988 at HT2. The last two HT0 steps
are enlarged. The rank at depth one is eight.

At HT1 start with deep 3 at depth 10, offsets [0,960), rank zero,
and shallow at depth 9, offsets [480,512), rank one. The latter
have physical indices 992 through 1023 and leaf index j+480.
Use square 9 on each. On the deep side square 69 gives depth 8
offsets [0,240), then upgrade and a fixed join of width 81 gives
depth 7 offsets [0,120). On the shallow side square 81 and upgrade
give depth 7 offsets [120,128). These two kits have equal output
shapes but different port types. Continue separately with fixed
joins of widths 140,344,627 at depths 6,5,4. Now the offset
intervals are [0,15) and [15,16).

At depth 3 combine deep with deep on [0,7) and deep with shallow
on [7,8). At depth 2 combine the first band with itself on [0,3)
and the first with the second on [3,4). At depth 1 the left child
uses the first band twice and the right uses both. Capacities in
the last three steps are 1185,2283,9270. This is htOne false and
htOne true with rank nine.

## Naming and assembly

On each homogeneous band the name computes growAt of its tip
constructor. At each step the two child arguments have indices
2j and 2j+1 and proof arguments agree by proof irrelevance. Thus
the induction may check this equality by reduction at that level.
The three heterogeneous right steps at HT1 use exactly the combines
at offsets 7,3,1 from numberOne. At the top finish injects the
left child at offset 0 and right at offset 1. For any embedding of
Atom into Q with the advertised answers, restrict number followed by
that embedding to these two sides. The two Models proofs give AtTree
at 2 and 3. Root modulus equals rowMod by the three literal cases
124,78,90, and model.toLabel is the identity. Apply root_lists to
obtain the catalog and order prefix needed by request_order.
