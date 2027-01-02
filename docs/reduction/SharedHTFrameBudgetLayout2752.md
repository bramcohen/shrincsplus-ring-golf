# Identify the frame-indexed budget with the HT shape budget

Number the root one, the left child of `j` by `2*j`, and its right
child by `2*j+1`. A shape position records its frame number and
whether it is a tip. The tip contributes weight `w` and every internal
position contributes weight one. For an assigned budget function
`B`, write `F(sh,j)` for the sum of these weights times `B` on all
positions of `sh` rooted at `j`.

The recursive assignment has `B j = T`. At a join with residue clock
`s = reach rho T`, its child assignments start at `(s+1)/2` and `s/2`.
By induction on the priced shape,

```text
F(sh,j) = T + WShape w sh rho T.
```

At a tip, this is `w*T = T + (w−1)*T` for `w ≥ 1`. At a join, the
children supply the two inductive terms. Their leading charges add
to `s`, while the current position adds `T`. At the root remove its
leading `T`, since it emits offers instead of materializing an output
record. The sum over the remaining positions is exactly `WShape`.

For each HT layer the shape position list, with the root removed, is
a permutation of frame numbers `2` through `count l−1` with tip flag
`count l/2 ≤ j`. For HT0 and HT2 this is the complete binary tree through
depth nine. HT1 is complete through depth nine, with one more level on
all but the last depth-nine segment. Its short subtree begins at frame
31. The short subtree has depth five, giving tip frames `992..1023`
there; the other tips are `1024..1983`. Consequently the three shapes
have 1022, 1982, and 1022 nonroot frames respectively. I independently
traversed the three shape expressions and compared the frame indexes,
tip flags, and internal moduli with the installed schedules. Every
position matched. The geometry comparison does not need equal output
capacities: the proof deliberately uses the old HT0 widths at its two
enlarged levels.

A finite executable version sorts the generated position descriptors
by frame number and compares their list to the installed interval and
tip flags. The sorting permutation and the equality of those lists
transfer any additive weight, in particular `frameQueryWeight l j * B j`.
Set `w = tipQueryCount l`. Together with the physical offer budget,
this replaces the frame sum in `catalogue_search_bill` by the ordinary
`WShape` expression. The residue coupling still supplies the recursive
assignment and the sufficient catalogue cutoff at each frame.
