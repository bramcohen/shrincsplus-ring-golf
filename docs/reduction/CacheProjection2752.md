# Reconstruct the cache from the 978 proofs

This refines the CachedRows estimate of LargestWritten2752.
Use Alias29.FastRows in Alias29CachedRows at 4154bdc79.
No arithmetic proposal or old proof changes. Preserve fromGrid,
fromMark and branch for other clients and the final validRows proof.

## Interface

```lean
abbrev Certified := {t : Cache // t.valid}

def ofGrid {b s m k a c : Nat} {v : Int} (h : code b s m k a c = v) : Certified :=
  ⟨.entry ⟨false,b,s,m,k,a,c⟩ v, fromGrid b s m k a c h⟩

def ofMark {b s m k a c : Nat} {v : Int}
    (h : markValue b s m k a c base = v) : Certified :=
  ⟨.entry ⟨true,b,s,m,k,a,c⟩ v, fromMark b s m k a c h⟩

def branchC (i : Nat) (l r : Certified) : Certified :=
  ⟨.fork i l.val r.val, branch i l.property r.property⟩

theorem certifiedRead (t : Certified) (q : Query) :
    t.val.read q = q.compute
```

The last statement is Cache.correct t.val t.property q. Construct a
private certified value for each tab by replacing branch in its proof
expression by branchC and each fromGrid or fromMark application by
ofGrid or ofMark on just the last argument. Keep tab as the first
projection and tabok as the second. In particular a marked entry of
value zero still has its query and its mark. At an entry the six
arguments and v follow from the equality type of the projection.
At a fork, the induction hypotheses identify both projected children
and the supplied cut is unchanged. Constructor congruence identifies
the projected parent. No proof equality or equality of evaluation
times is needed. This proof also preserves the fallback query when
a leaf misses.

## Independent reconstruction

Read the 142 Eval and MEval imports in Alias29CachedRows. For an
n-way right associated conjunction, record the left and right
expressions for conjunct i (zero based) under a projection of i
successive .2 fields followed by .1 unless i is last. At the last
conjunct omit .1, also for n = 1. This names exactly 978 equalities.
For each tab proof, substitute every leaf from the recorded expressions,
checking the corresponding six arguments against the old application.
Change every branch token to .fork and compare the resulting expression
against the tab body modulo whitespace. All 41 bodies agree, covering
396 unmarked entries, 582 marked entries and 937 forks.

The 54,351 B old proof expressions become 40,659 B with implicit
leaf arguments, plus 937 B to spell branchC. Retain the original
41 × 140 B projection allowance and 6,000 B helper allowance. Thus
149,300 − 40,659 − 937 − 5,740 − 6,000 = **95,964 B** estimated
saving on the 156,301 B trial base. This replaces the earlier 83,209 B
estimate. If implicit inference is slow, supply the six numbers
explicitly and keep the same correctness proof. FullRoute credit
requires checking the mixed tab at index 384, the two endpoint tabs,
all the other tabs and the final known.valid consumer.
