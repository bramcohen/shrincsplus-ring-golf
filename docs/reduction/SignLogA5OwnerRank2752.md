# A single owner induction including callbacks

Fix Front, Launch and the initial bank. Use a phase invariant
I(s,t,n) indexed by a common residual budget n excluding callback
credit but including the final exit. Carry Held separately. Prove

    pairBudget s t (n + credit s) (n + credit t)

by strong induction on n + slots s. The local progress obligation
at each phase has the following alternatives.

* At a miss on each side require the caller's PC 55, control,
  stack, link and n ≥ 7. Run miss_return on each side, transporting
  the three instructions to the log image via suffix_old, suffix_new
  and ownerCheck. The link is outside the stop windows. Both dry
  prefixes have length 3 and each Back 0 gives RetryCut.zero of
  length 49. Memory is unchanged, the stack is restored, and
  3 + (49 − 45) = 7. At seek+600 prepend full_exit, costing one more.
* Between callbacks exhibit an OwnerWalk to u,v with cost bound k,
  the next I(u,v,m), m+k ≤ n and m < n. Both counts are unchanged,
  so the rank drops even on cache hits or an empty scan. Transport
  Held, apply induction, prepend the walk and weaken the two bounds.
  Neither equal run lengths nor a charge on the number of hashes
  alone suffices here.
* At a callback require n ≥ 84845 and the root, station, count
  and conditional read premises of Front.offerPair. Give the next I
  at the same n on each paired resume, with Done, Resume, restored
  packet and PC equality available. Front.offerPair supplies Held
  and a strictly smaller physical slot count. Thus the same induction
  covers every rejection. No successor is required on a terminal draw.

The induction is independent of how the traversal accounts for its
noncallback work. At entry one can even charge 2568 for every indexed
append, avoiding an amortized bound over its chain lengths. Using
the other event bounds of SignLogAtRequestTraversal gives

    320·63620 + 40·1150000 + 2568·24500 + 11·23224848 + 500000
      + 450·13504 + 267·4480 + 63620 + 84845 = 392669153.

Here 267 includes the eight calls of each cold fill. The 138-step
undrawn callback already includes its call, and credit also pays the
draw premium. Adding the initial credit 158869778 leaves 114772490
steps spare below 666311421. Thus any starting n ≤ 507441643 works
for both sides. This proves a reduction to the phase obligations.
It does not establish those event counts or the local progress
obligation from initial allocation alone.
