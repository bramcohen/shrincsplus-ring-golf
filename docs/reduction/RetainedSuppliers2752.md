# Two physical obligations for retained places and retained histories

The reader needs a statement about outcomes on one oracle. The First
comparison needs an inequality between masses of histories at a fixed
target. The two uses of "retained" have different domains. Neither
statement supplies the other. This note gives the interfaces and the
remaining checks for a proof from the implementation.

## 1. Reader on the destination oracle

Use [ReaderSupply at 0a3671a1f9](https://github.com/bramcohen/shrincsplus-ring-golf/blob/0a3671a1f9/src/SignLogReaderSupply2752.lean)
and the adjacent `SignLogReaderRetained2752.lean`. Fix one synchronized
successful sign and its `Visit` data other than the retained proof.
Write K for the global physical mask projected to this sign, with
its key and table coordinates. Distinguish K from the local field
`Visit.keep`. Put

    h   = gridDestP Δ d t x G ω a b
    sᵤ  = base + (u : Salt)
    Aᵤ  = h (msg sᵤ m)
    Vᵤq = evalWithAnswerFn h (visit sᵤ Aᵤ q).

Here i is the absolute winning index and p the winning point.
The required `CapReplay.Retained S visit mark m base h i p keep` is

    keep p = true
    ∀ q, keep q = true → ∃ sa a out, (S sa a).outcome h q = .inr out
    ∀ u < i, ∀ q, Digest.pick mark Aᵤ = some q → keep q = true →
      ∃ out, Vᵤq = .inr out.

The second line allows one witness per place. The third fixes both
inputs to the earlier query, even if a history check skipped that
visit. The visit is evaluated from its launch state without testing
the scan history again. All three lines use h. To identify the site
words with the scan, use `line`, `recFree`, `upperFree` and the grid
read equation through i. Check `support` on those same selector values.
An equality on message sites alone gives no equality on tree queries.

### Supplying the actual interface using only observed calls

This is the shorter route. At this revision `Visit.keep` is supplied
per sign. No field identifies it with K everywhere. Keep K fixed in
the probability law, H, the selector and the opening. Suppose we have
support with K on the specified sites, K(p) true, and the following
local fact about actual logged failures

    ∀ (v,s) ∈ fs, ∀ q, addrEq s q v → K(q) = false.             (R)

Then we can construct the local mask and its retained proof.

* Put keep(q) equal to K(q) AND the test that some u ≤ i has
  `pick mark Aᵤ = some q`. This is a finite Boolean test.
  `selectPhys_some` on `Success.selected` gives the winning pick,
  so keep(p) is true.
* For any earlier pick q apply `Success.pre.past`. Either (q,s)
  itself is logged for some s, or there is a logged (v,s) with
  `addrEq s q v`. In the first case use reflexivity by cases on s.
  In both cases (R) gives K(q) false. Thus picked follows by
  contradiction, even for skipped words.
* Any kept q therefore has witness u = i and q = p by uniqueness
  of the pick. Use (sᵢ,Aᵢ,out) for live, rewriting `Success.returned`
  by `result`, `ReplayFacts.compose` and `Stages.compose_eval`.
* On every support site, `siteWord` and `line` identify the selector
  word with Aᵤ. Unfold `decoded`. A missing pick gives none for
  both masks. A present pick witnesses its own membership in the
  finite test, so both decodings agree. Transfer support pointwise.
  The payload uses the original answer and opening and contains no
  keep argument. This proves all local mask obligations without
  changing the distribution of any random variable.

For (R), project the actual paid failures of this successful sign
to the log in order. Check that each retry adds exactly its failed
address and that skips and callback misses add none. At a failed
upper tree, replay only its successful ancestors to recover the
enabled tag. The recorded return-zero row with this incoming carry
and the same block answers witnesses W. Every q at that stage
address uses that same factor. At an owner failure the address fixes
the entire place. Use the owner simulation below in reverse, or
contradict an isolated return one by deterministic replay against
the observed failure. A caller rejection that terminates the sign
cannot be an earlier retry. Project the winner as in step 1 below.
This route needs exact correspondence of the **actual** logged
stages, grid and mask coordinates. A mere abstract failing outcome
does not certify a physical zero record. In particular do not use
`Retained.off` to prove (R), which would be circular.

### Stronger result if keep must equal K globally

Here take keep = K. The following sufficient replay argument exposes
the extra coverage needed by that specification.

Let I(q) consist of every (sᵤ,Aᵤ) in the third line selecting q,
together with one admissible launch pair per kept q. The latter may
repeat a member of the former. Its existence must be justified also
when no earlier word selects q. It need only launch the staged visit,
since the second line contains no pick condition.

1. Identify the winning point by `Success` and the sign readout.
   Prove that the physical mask keeps this point. For a mask obtained
   by excluding row failures, project each actual successful upper
   call to its success cylinder with the correct incoming tag.
   Disjointness from zeros excludes the upper failures. Project the
   successful owner return to `exitOne` as below. Check any additional
   mask restrictions separately.
2. For each kept q and pair in I(q), synchronize launch and the
   common startup on h. Starting at HT3, propagate the opposite tips
   and outgoing carry to HT2, HT1 and HT0 along q. At each step
   identify the leaf triples, address, incoming target, zero pad,
   initialized frames and row answers with those in the mask table y.
   This needs the grid projection on the relevant coordinates. Use
   the segment restrictions of `TargetStages` to localize reads.
   Prove completion with return zero or one. If zero, the enabled
   tag and row restriction must belong to the corresponding zero
   set, contradicting keep. If one, the success cylinder must be
   recognized by the selector, giving the next carry by common-request
   determinism. This induction makes the owner tag use a genuine
   `some` record. The default carry on `none` proves nothing here.
3. At owner entry let Z be the physical row-2 endpoints for that
   launch. Establish on every used zero-base query j that

       y(L.leaf.block q j) = h(Ψ_Z((L.leaf.block q j).1)).

   Here Ψ translates the quarter pair by XOR with the two physical
   endpoints and preserves its header and label. Other queries in
   the simulation are unchanged. Check the equation for each launch.
   Reusing a single Z requires the complete deep chains to give the
   same endpoints with different capture digits. Fix the other table
   coordinates as in the projection. Equality of address layouts
   alone would allow different answers.

   Now owner W is the negation of isolated `exitOne`, including
   nontermination as failure. Clear W therefore supplies a finite
   successful trace. Simulate this trace from the physical launch.
   Start with cleared menu flags. Maintain equal heap control,
   readiness, degree-zero triples and links. The quarter query
   equation handles the first differing inputs, and equal answers
   synchronize subsequent chain steps. Capture digits affect the
   saved bytes at offsets 24 through 47, which the menu control
   never reads. Half calls use the equal triples. The same callbacks
   and saved link therefore give return one. Follow the success
   continuation to the output and use `ReplayFacts.compose` and
   `Stages.compose_eval` to pass between visit and staged outcomes.
   Choose the extra pair for live and specialize to each earlier
   pair for picked.

**Coverage still needed.** [ReaderRowsLog §§3–4 at 0a3671a1f9](https://github.com/bramcohen/shrincsplus-ring-golf/blob/0a3671a1f9/docs/reduction/ReaderRowsLog2752.md)
defines the paid upper records by completed invocations in successful
signs. For step 2 one needs every relevant virtual invocation to have
a matching recorded local trace, or a separate proof of its successful
continuation. For example, an uncovered restriction could have neither
a zero record nor a success record. It then passes that zero test and
the next tag can be disabled. Even an owner success at the default
carry would give no actual upper return. This is a gap in the inference,
not a demonstrated reachable counterexample. One possible repair is to
prove reachability by varying the message sites while preserving the
tree restrictions, obtaining a successful sign and matching local
records. This requires a legal selection and a successful suffix for
the modified sign. Another is to use complete isolated upper relations
and recheck disjointness, mask laws and termination for that enlarged
domain. Neither follows from cylinder disjointness.

For the narrower exclusion conclusion, inspect `Prefix.offAt`.
An owner failure uses `pre.source` to recover u and its pick, and
address equality gives the same q, contradicting picked. An upper
failure contradicts live by `apartAt` and the shared stage address.
Thus `Retained.off` follows with the existing replay and success
fields. The local construction above avoids the stronger specification.

## 2. First at a fixed ticket

Use [RetainedConcrete at 2492e7b217](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2492e7b217/src/Uniform2752RetainedConcrete.lean)
and the adjacent Timeline and Physical files. For each e in
`MiddleBand.endpoints false (fourth k q)`, each j in J (valid gives
j < 36), and each b with `FirstCover.supported k j b`, set

    p = spec (price e j b) (firstPlan q (R e j b)) K z u d.

The physical input of `Retained.Concrete.quoted` is
`p.physicalCap k e j b`. Fix any t with `p.admissible k e t`, any
S ⊆ Fin q with |S| = p.incoming t, any n in Fin 5 and any ordered
δ from Fin n.val to p.Shift. Write

    D      = {xs ∈ p.routes | p.triple xs = b}
    F      = p.routeAt k j t S δ
    B(r,c) = Σ x, p.shiftCost k j t n.val (Event.path k r) c x
    L(i,r) = Σ xs ∈ D with p.nearTag xs = i, F xs r.

Prove both inequalities

    ∀ r, L(0,r) ≤ p.initial.zero · B(r,normal)
    ∀ a ∈ Fin 6, ∀ r, L(a.val+1,r) ≤
        p.initial.mass a · avg (fun exit => B(r,exitChange k j r a exit)).

Here avg gives each Boolean exit weight 1/2. The sum over histories x
uses eleven block costs at the directions of the given path, multiplied
once by

    (p.terminalRate t / 2048)^n · (width k − 1)^(q − p.incoming t) / (width k)^q.

### Counting argument and its boundary

At this point the log correspondence is upstream. One must already
have the prescribed helper tapes, uniform rank pool and exact events
of First. A single signer trace supplies no counting measure. For
this interface expand `spec`, so F uses `Tariff.routeAt` with
`firstPlan` and `termList K q z u d`. The two inequalities are the
history premise of `FirstCover.Tariff.covers_histories`. Invoking
that theorem in the forward direction consumes them.

The proof to transcribe is [RetainedContact §§1–8](RetainedContact2752.md).

1. Expand the joint weight by distributivity, fixing r throughout.
   Keep each injection of markers, footprint labels and guard labels,
   and sum all routes of the given tag together. In the free case the
   first target one after j determines the free turn for either exit.
   Otherwise the assigned near helper bit chooses a compulsory
   arrival or an ordinary change with release. Charge its half once.
   Resample target rank indices only. The ticket bits remain fixed.
2. In each block project the pool to the target and C entering and m
   arriving helper indices. Record their draws in the timeline order,
   with the l additional arrivals ordered at weight 1/l! and compulsory
   arrival separate. A run reading L bits has 2^(4−L) completions.
   Spread its mass equally. Keep the indicator for equality of the
   evaluated miss mask with the original until summing over masks.
   This keeps free misses in the flag update and pays each compatible
   history once with its multiplicities, including equal draws.
3. For a fixed history apply inequality (3) there. Condition first
   on exactly S, giving the width factor above. Process requests by
   date, preserving the exclusions on names, mandatory bits and
   survivor sets. Split a released transition into basic mass and
   reachable short-lag excess before assigning matching edges. Use
   the matching and root bounds of §§4–6, including the first-root
   front and guard bounds. They leave the falling arrival factors,
   paid miss prices, n guard rates and a factor 2^(−L) per run.
   The latter cancels 2^L from the rank projection in (2). Summing
   histories gives the stated B times the front and the exit weight.
   Empty fibres cost zero. These counting bounds are substantive
   inputs to the sketch, still to be justified in the formal supplier.
4. Only after that comparison use `sum_price` and `Rank.atom_equiv`
   to evaluate the sum with all directions false and group tickets.
   Numerical count cutoffs do not remove any admissible t from the
   physical obligation.

For the compact width 32, load 29 tariff T the additional check is

    T.blockPrice z f = P(z, f.val div 2)
    P(z,g) = (max_{0 ≤ a < 4} A(g,4z+a) + 31) div 32.

Indeed A(g,4z+a) ≤ 32 P(z,g). Replacing all four arrival integers
by that upper multiple leaves the rounded maximum unchanged. Preserve
`Tariff.support` independently and check the original price, front
and guard fields. I ran `RetainedTariff2752.py` at 2492e7b217 and
obtained 612 cases, 59 distinct front vectors and 53,856 preserved
block prices. This checks the representation only. For example, a
zero front on a positive age sum would invalidate the inequality
while leaving every block equation intact.

The reader's exclusion says nothing about label multiplicities or
prices. Conversely a bound on a sum of routes supplies no individual
successful return at a specified oracle. The similarly named reader
incidence bound on Fin 14 is separate from both obligations.
