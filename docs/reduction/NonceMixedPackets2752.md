# Charge a listed chain to a birth

Transcribe NonceExitCalls2752 at a198c0b72, chain addresses,
with AuditReaderNormalized2752 at 3d212e03b, step 2. Use
Ordered.canonical at every rank on the right. The address target
in Count is

~~~lean
theorem rankPacket (a : AtRank g (Ordered.canonical p) o t i f)
    (e : ℕ) (he : e ≤ 7) :
    ∃ k, f.input g e = ringQuery
      (Ordered.dependency (vectorAt p (Ordered.canonical p) g) o t i k)
~~~

At seven take none. In the quarter case use pairAddress and
the two operand projections. In the half case take the two
children supplied by AtRank. The right one supplies highBound.
Use pairAddress with nonce zero. Each projected child endpoint
is its label at zero. Apply throughFill with startAt for that
quarter as in atRankValue, and tipValue to identify the ordered
tip arguments. At e below seven take some (6-e). The degree
of stepPort is exactly e. Use unaryAddress at the appropriate
site and atRankValue at 6-e, whose machine degree is e+1.

Given actual Arm load equalities and matching header, base
and nonce, the head of requests is f.input g 7. Its tail is
remaining at f.node g 7 by node_top. Induct on the degree n ≤ 7.
At n+1 the head is f.input g n, and the new absorbed triple is
f.node g n by node_next. This proves membership in the displayed
family for every actual call. At a born slot z in K use rankPacket
and the same birth for every such member. Pair with the permissions
of Listed, without changing the trace list, to obtain GoodAt.
