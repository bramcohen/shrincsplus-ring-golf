# Producing the ordinary selection inputs

This supplements NonceLowAudit for 6.2.2.5.4.1.5.7.1. Conditional
paper pass on the same selected plan, reference arithmetic and
matching hypotheses as the surrounding rows. Pins are 9b5586cc3
for Lean, 06c5aa641 for InteriorTariffKeys and InteriorRateCertificates,
931573321 for InteriorRecordPorts and 415c12ba0 for bandRateInputs.

## The finite cap to record

In Uniform2752InteriorBandRates take K = RK and R = PK. For each
selected band use I = bandRateInputs k q c. The needed comparison is

    ∀ t f : ℕ, I.j < t → t < 36 → f < 8 →
      (slotAt (rates K R I) t f).2 ≤ K.unit

Read this from the existing slot charges before discarding their
second components. Cert.charge followed by reduction of entry identifies
this coordinate with vmax (window K I (v.take t) t f) for the certificate
v in InteriorRateCertificates. The window has ten terms. No checks
on arrival representatives enter this argument.

I traced the replay used by ef5f15b29, without rerunning its full
calculation. At 8c40dede8b InteriorStrictPairs.run takes every selected
cap, calling F.P.rates with cover_price=F.price. Follow InteriorCheap
through InteriorBandTicks and InteriorFrozen to InteriorFold, whose P
is InteriorPrices via Interior. In InteriorPrices.rates every t except
j executes the loop over all eight flags. Each v is computed at block
t//4 and the corresponding Slot stores max(v). site returns zero for
a zero base. Otherwise it asserts amount < UNIT before returning.
UNIT is 2048 times 32. Memoized calls reuse an already checked value.
The adjusted vector also meets a strict maximum assertion in
InteriorFold.price. Thus the reported strict replay of 9704 cases
with assertions enabled covers the cap for every such call, subject
to the recipe agreement used by that audit. A run with Python
assertions disabled would not be this evidence. The condition is
also directly checkable on the installed slots in the Lean replay.

## Layout and weight

Fix j<t<36. Use the root-tagged sites in InteriorRecordPorts. Let S
be the union of the marker sites of supported terms at this root.
D and O are the two separate tags outside S. Each role points to
its unique singleton. Read k on S as the actual GridKey and extend
arbitrarily elsewhere. Validity follows from occupation in a witness
term, and injection on S follows from a single site per key. Use
the full family k S T for L.markers t, T the polynomial at q and
I.cover.getD t 0. Use coefficient one on D and O singletons and
Later.coeff TK.weight T (shape k A) on that family. These clauses
are disjoint even for empty A. Elsewhere use zero. They are
nonnegative by coeff_nonneg.

Check this extension against slotMass. Each supported marker term
is an antichain of size at most four with at least one representing
entry (otherwise earlyCoeff vanishes). Projecting the site's root
tag away preserves the key counts bijectively. By Actual.vector_eq
each representing entry has exactly the projected shape vector.
The multiplicity distinctness argument of InteriorTariffKeys before
and after sorting gives at most one such entry **in the list**.
Thus the sum in earlyCoeff is the single numerator divided by weight,
and the supremum in Later.coeff is that same numerator before division.
The shape belongs to keys T, giving family membership. This handles
the empty product too. Extra admitted terms cost nonnegative amounts
and can be included after mapping the supported terms. Distinct
entries with the same vector would break this step, since two equal
positive summands would exceed their maximum. Direct and outer
supported masses are one by definition.

## Prices and donors

Use the actual flag f of block t/4, with f<8. Write w for the window
above. For each site at this root use position i equal to 0, 1 or
2 + (k x).1.val for D, O or marker x. Set the undeducted price to

    P x = 2048 * (w.getD i 0 : ℚ) / K.unit

or zero on suppressed sites. This is exactly the site ceiling in
numerator units, since 65536 = 2048 · 32. Use the prefix v.take t
throughout. For i≤9 all ordinary transport lags are at least ten,
so no row at or after t is read. For direct and outer, unfold cost
on a singleton with coefficient one. For every marker simply divide
P by 2048. Each yields the required comparison by window_at, with
zero handled by nonnegativity. These are undeducted bounds. Preserve
the separate matching, first payment and suppression argument of
InteriorHistory for their subsequent use.

For the donor use the selected coordinate divided by K.alpha, at
0, 1 or 2 + (kind (k x)).val respectively. This gives ad, ao and
am by reflexivity. These are precisely the outgoing prices before
the enabled test in take. InteriorRecordPorts gives the enabled bit
at each required earlier donor. Never use the compressed kind to
prove key injection.

Aligned follows from the installed constants and eight shapes.
Transform.matched supplies tariff compatibility. Take c equal to
I.cover.getD t 0, giving table by definition and Words.complete by
InteriorTariffKeys. Now apply Layout.ordinary_paid for arbitrary J.
Its Cert.ordinary uses the slot cap above and Cert.covers for the
same flag. It applies Layout.priced_sel with first_adjusted on D,O
and marker_adjusted on S. This supplies the selection input without
requiring an independent run for the four arrival flags.
