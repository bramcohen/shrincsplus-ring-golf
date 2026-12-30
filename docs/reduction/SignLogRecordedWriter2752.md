# Recovering the paid indices from the physical scan

Use CapIssue.Recorded.Trace z h tag V i j fs. Write a u for
answer z h u and r u for saltAt z h u. The next invariant produces
a list L of Nat × Place × Stage, newest first, with these properties.

* L.map Prod.snd = fs and L.length = j.
* All first coordinates are below i and pairwise strictly decreasing.
* Each (u,p,f) in L satisfies pick tag (a u) = some p and the
  evaluation of V (r u) (a u) p at h equals Sum.inl f.
* For every Reader.Plan A with the same tag and word function,
  if A.failed u f for each (u,p,f) in L then A.Past i j fs.

The last item is quantified over plans because a retry adds a new
paid index which the plan for just the previous list need not contain.
At start use the empty list and Plan.start. A skip preserves the list,
increases the bound, and applies Past.skip to the supplied plan.
A retry prepends (i,p,f), above every older index. Selection gives
the pick by selectPhys_some. The other evidence for the new head
is the evaluation in the Trace constructor. Restrict the supplied
plan's coverage to the previous list and use Past.retry at the new head.
These steps preserve occurrence indices, including the gaps left by
skips. No assumption of unique origins from an arbitrary Past is made.

For K : Place → Bool suppose every retained place is outside the
recorded exclusions. Define the exact plan on L, setting failed u f
to the existence of p with (u,p,f) in L. Its excludes field follows
from the original pick at u (option injection), the projected entry
in fs and the hypothesis on K. Apply the last item above. At a selected
winner p, any such K with K p = true gives Plan.Past and a live final
cell. In particular the singleton set of the winning place always
works by selectPhys_some. This specialization proves existence of
an exact paid plan without an extra assumption on an installed map.

The resulting plan has exactly j prior failure occurrences and charges
no skipped indices. Through i all choices of K as above have identical
cells. Each earlier cell is absent by Past.missed. The final cell is
some (a i).toFin. This supplies the writer prefix at the concrete
scan index and allows Plan.Past.winner given a bound and agreement
of the digest table through i. It does not identify an installed
retention map or prove that table agreement.

Use the existing ReaderWriterMiss2752 module from commit 27aa0ab25
without changing its definitions or proofs.
