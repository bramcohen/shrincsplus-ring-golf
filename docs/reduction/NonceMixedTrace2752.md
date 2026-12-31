# Trace discipline for normalized calls

Specialize the construction of AuditReaderNormalized2752 at
3d212e03b and NonceExitCalls2752 at a198c0b72. Use predicates
K on slots so a boundary uses membership in its live set and
the terminal condition uses Hot at the physical return.

~~~lean
def GoodAt (p : Place) (g : Hash) {h : Height} (K : Slot h → Prop)
    (s t : MachineState) (n : ℕ) :=
  Prefix image g ownerStop s t n ∧
  ∃ qs, TracePrefix g ownerStop s t n qs ∧ ∀ q ∈ qs,
    permitted (.leaf p) q ∧
    Ordered.tracked (vectorAt p (Ordered.canonical p) g) K q
~~~

Forget the second conjunct for ordinary good. Pointwise inclusion
of K preserves tracked using the same witness and slot. At fixed
K concatenate lists using TracePrefix.trans and split membership.
Use the empty list for Dry and a singleton for a hash given the
ordinary permission and the tracked predicate.

At a returned prefix evaluate TracePrefix at zero. The residual
calls vanish and the list is the entire Canon.L at n. A read at
any j ≤ n belongs to it by calls_split at j and n-j, because
queryList and calls have the identical constructor fold. When
K is Hot at the left endpoint of r.Returns, trackedAllowed gives
the precise check at the peer with equal presence. For the
focused hash, focusedVector changes the labels in that check
to the physical vector. At zero no check is needed. At one use
the previously established At, endpoint coverage and upper
presence to apply checkedAt and resultAt. No converse of the
row permission is assumed.
