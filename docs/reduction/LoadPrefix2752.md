# T07. Reuse complete checked subtrees on loads 15, 16, 19, 20 and 21

Use 2ca184d20, including the checked stage records. This resolves
the three-date suggestion of ReaderTime2752 with an explicit cut
and without a per-key hit witness. Keep later dates unchanged in
this first variant. The separate LoadRare proposal is unnecessary
for the transport argument.

## Transfer lemma

In Alias29.Integer.Recover, with phase meaning the Recover function,
use this statement on each selected subtree.

```lean
theorem prefixTest {q d : Nat} (hd : d ≤ 3) (a : Nat → Nat)
    (ha : a = phase 16 q d) (s : CheckedStage q d) (t : Tree)
    (h : Tree.test s.c t = true) : Tree.test a t = true := by
  have e : a = s.c := ha.trans ((lastThree 16 q d hd).trans s.C.symm)
  rw [e]
  exact h
```

The induction behind lastThree is exact. At zero both functions
are stopAt. At a successor d+1 ≤ 3, the induction hypothesis
identifies the previous phase and max 8 (10-d) = 10-d. Thus the
modified edge clock is the original clock and both recurrences
coincide. At d+1 = 4 this argument fails since max 8 7 = 8.
No statement here extends the lemma past three.

Neither shape equality nor key inclusion appears in prefixTest.
On a cache miss, s.c uses the original recurrence and correctness
is unchanged. Inclusion matters only for cost. Substitution is
at the level of whole functions. A selected subtree needs a single
kernel decision on the checked read, with no recurrence certificate
for each path. For example in Recover.Load15 the unchanged type is

```lean
theorem q1LL : Tree.test a1 t1.left.left = true :=
  prefixTest (q := 15) (d := 1) (by decide) a1 A1
    Alias29.Integer.Alias29Check15.s1 t1.left.left (by decide +kernel)
```

## Prefix invariant and cut

At each of stages 1, 2, 3 the new loop lists 4961 keys in
increasing order, since its outer-to-inner coordinates are
tz, ty, tx, z, y, x, k and all digits are in range. The three
ordinary counters x,y,z start at their respective bits. After
subtracting these bits the four nonnegative counters sum to at
most 10 minus the number of set bits. For h set bits this gives
choose(14-h,4) keys per tag by adding one slack variable.
These counts are 1001, 715, 495, 330. The old keys are exactly
the initial 2926 (tz zero), 1716 (tz and ty zero), and 1001
(all three zero) respectively. At each split the pivot is the
first key of the right interval. Induction on the building interval
therefore gives a hit for every key in the old list.

Start at [0,4961). Replace [l,r) at each step by its two children
split at floor((l+r)/2). For an interval within the old prefix
take the checked read. For one outside it retain the old proof.
If it straddles the boundary split again down to depth six, then
retain that whole last block. Split L at stage one once more to
keep both existing quarter names. This gives exactly the following
disjoint certificates, in traversal order.

| Stage | Checked read paths and sizes | Depth-six blocks covered | Recurrence checks left | New decisions |
|---:|---|---:|---:|---:|
| 1 | LL 1240, LR 1240, RLLL 310, RLLRLL 77 | 37 | 27 | 31 |
| 2 | LL 1240, LRLL 310, LRLRL 155 | 22 | 42 | 45 |
| 3 | LLL 620, LLRL 310 | 12 | 52 | 54 |

Combine children with Tree.join, preserving every quarter and
root statement. Stage one retains the separate LL, LR, RL, RR
files for loads 15 and 21. Move the existing w1,V1,C1,A2
proofs from Join to the head of Stage2 after importing Stage1.
Move B2,w2,V2,C2,A3 analogously to Stage3 after importing Stage2.
No proof changes there. The same names flow back to Join. Import
the corresponding Check B for s1 and Check C for s2 and s3.
All five Check C closures contain no matching Load files, and
all affected roots already reach Check C.

## Estimate, not timing credit

Of 2560 terminal decisions across eight dates, replace 355
recurrence checks by 45 read checks. The other 2205 are unchanged.
The 27510 selected leaves use existing certified values. The frozen
TR7 clipped full-check body cost is 14403.89 CPU s, of which
5635.63 is on the first three dates. Allocate each observed module
in proportion to its selected leaves, separating the four Stage1
files where present. For those files intersect [0,2867) with
[0,1240), [1240,2480), [2480,3720), [3720,4961) before dividing
by that file's own length. For the other observations use
2867/4961, 1705/4961 or 930/4961. The exposed amounts are
1176.75, 615.88 and 336.00 CPU s. The broader archive basis of
14411.89 is separate.

If checked reads and transfer together cost a fraction r of that
exposure, the scenario saving is 2128.62*(1-r) CPU s. At half cost
this is 1064.31 s. At equal cost it is zero and it can be negative.
This proxy assumes no extra fixed cost. Include new import and
serialization costs, kernel replay and peak memory in any actual
comparison. No positive time credit before the probes.
