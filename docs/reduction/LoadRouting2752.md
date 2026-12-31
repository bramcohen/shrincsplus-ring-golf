# Complete the shared prefix inside a mixed quarter

Base 6d707271b8. Work in Alias29.Integer.Recover. For a stage
whose two functions agree, the selection predicate may depend on
the key. In particular it may use the highest three tag bits.
This does not require an equation between the trees.

```lean
theorem routeTest {q d : Nat} {a : Nat → Nat}
    (ha : a = phase 16 q d) (s : CheckedStage q d) (hd : d ≤ 3) {t : Tree}
    (h : Tree.test (fun k => if k < 2^(23-d) then s.c k else a k) t = true) :
    Tree.test a t = true := by
  have e : s.c = a := ((ha.trans (lastThree 16 q d hd)).trans s.C.symm).symm
  simpa only [e, ite_self] using h
```

The equation follows by composing the phase transport of LoadPrefix2752
with the checked stage field. Replacing the checked function by a makes
both branches identical. This proves the claim even for keys outside the
intended support or d = 0. For example in Load16 use

```lean
theorem q2LR : Tree.test a2 t2.left.right = true :=
  routeTest A2 Alias29Check16.s2 (by decide)
    (by apply four <;> apply Tree.join <;> decide +kernel)
```

Use this on RL of date one, LR of date two, LL of date three.
Keep the wholly cached quarters and half as before. For other
quarters apply three binary splits, also used inside routeTest.
Thus the largest terminal block containing ordinary evaluations
has at most ceil(4961/32) = 156 keys. This doubles the previous
bound of 78 and needs a memory probe. If necessary restore four
splits inside a quarter without changing routeTest.

## Coverage and accounting

The four base-32 digits occupy bits 0 through 19. The three
upper bits tx, ty, tz occupy bits 20, 21, 22 in that order.
The test k < 2^(23-d) says exactly that the top d bits vanish
on this support. Apply the counts of LoadPrefix2752. The last
included and first excluded keys independently check the cuts.

| d | Last included | Threshold | First excluded | Keys reused | Additional |
|---|---:|---:|---:|---:|---:|
| 1 | 3408928 | 4194304 | 4227072 | 2926 | 59 |
| 2 | 1343520 | 2097152 | 2098176 | 1716 | 11 |
| 3 | 327680 | 1048576 | 1048608 | 1001 | 71 |

This transfers 987 more evaluations across seven loads. The three
early test counts are 2+2×8, 1+3×8, 4×8 for T07 and one fewer
on the first date for T12. Including the existing 80 late tests per
load, T07 goes from 1050 to 775 and T12 from 418 to 308.
Totals exclude unchanged broad tests. Additional gross exposure
under the previous half-cost scenario scales with the 141 extra
keys per load, subject to the new branch cost and memory probe.
No measured CPU credit.
