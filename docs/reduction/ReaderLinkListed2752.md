# Exact owner lists with checked headers

The nonce consumers on the green base require the exact list interface of
c333f0c6e and da5d86177. An existential trace alone does not identify the
slot which paid for a call. Use the following refinement inside A5.Chain.

```lean
def Listed (p : Place) (q : Hash) (s t : MachineState) (n : ℕ) (xs : List Query) :=
  Prefix image q ownerStop s t n ∧ TracePrefix q ownerStop s t n xs ∧
    ∀ a ∈ xs, ownerChecked (.leaf p) a

theorem Listed.goodPath {xs : List Query} (l : Listed p q s t n xs) :
    good q ownerStop (.leaf p) s t n := ⟨l.1,xs,l.2⟩
```

Compose two witnesses at the common intermediate state using Prefix.trans
and TracePrefix.trans. Membership in the appended list splits into membership
on one side, giving exactly the required ownerChecked proof. A dry segment
supplies the empty list. At a single hash instruction with valid arguments,
use the singleton trace and the packet's checked header. The three suppliers
are checkedQuery for the pair and unary chain, OfferAt.checked for the offer,
and rootChecked for the root. Rewrite hashInput using the packet identity
before passing to the caller. No implication from permitted to ownerChecked
is needed.

Induct over the number n of remaining unary calls. At zero, the check and
exit are dry. At n+1 the dry check contributes no element, the unary call
contributes the packet at serial base n, and the induction hypothesis on
the absorbed triple contributes the tail. Prepending the initial pair gives
exactly Chain.requests in execution order. The quarter and half entry
segments and the root prelude and return contribute no requests. The offer
callback keeps the offer singleton on both exits as the suffix is dry.

At a consumer of good, hide the exact list by Listed.goodPath. At a consumer
of GoodAt, retain the trace and project (path.2.2 q mem).1 for permission.
The separate tracking proof is still required, from the live slot or public
classification. Thus no new premise is imposed on the final reader bound.
This adapts the existing exact-list proof to the strengthened A5.good of
ReaderLinkHeaderFactor2752.
