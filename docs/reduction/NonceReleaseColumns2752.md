# Upper release and the installed sampling data (R.13.7)

Fix d, hb, Q, sites, MemberTab as in NonceWinnerColumns2752. Write
P d = directPlan hb Q sites d. For any replacement L of d.release put
e = {d with release := L}. For all i,j,t we have

    (P e).mask i j D t = (P d).mask i j D t
    (P e).fixedTable i j D t = (P d).fixedTable i j D t.

The issue here is dependence on the chosen family index. Equality of
all response functions is unnecessary. Project each Family to the
record (C, decode, Presc, word). For any vector of such records form
the same dependent choice of index and cell as gateAt, using the first
two components. This is definitionally the original gateAt when applied
to a projection. FreeGate inspects only this choice and Presc. Thus
equal projections give identical N1 by mem_N1 and extensionality.
The nondeep part of placeT reads the same choice, Presc and word, and
returns either that word, the supplied answer or the background.
It also factors through the projection. In particular, equality of
projections suffices even if more than one family can decode a query.

In the installed direct construction changing release alters upperRelease.
The four projections agree by cases. Quarter, middle and recorded do not
read upperRelease. Upper decodes membership in cells, with Presc chosen
using chain, phys and fixedP, and word W. Its uavail field enters ans
and Hit, neither of which occurs in the projection. The deep coordinates,
kind, genuine operands, D, U and background are unchanged. Hence the
same Ndeep, N1 and key give the same freeP. The answers in installedGate
use the same salt, seed, deep addresses, background, installation and
raw table. Comparing placeT gives the second equality.

Consequently a ConcretePopulationSpec S admits a release update by
transporting hmask and hfix and leaving the rest of its kernel alone.
If S.d is ordered as in NonceWinnerColumns2752, it stays ordered:
the two changed fields of orderedData, cache and quarterExam, depend on
row and owner inputs only. Apply winnerSpec to this updated spec.
For any chosen policy L0 : RawTable → History size → Query → Bool,
use L t = L0 t.val.2.1.1. ReleaseOnBase then follows by directRaw on
the resulting spec, and winnerSpecDraw supplies AtDraw.

This is a construction with policy as a parameter. It gives no release
equality on the original spec, no equivalence of executions and no cost
bound for a changed policy. The availability and hit estimates must be
proved for the same selected policy. In particular changing availability
on a chain query can change Hit even though all sampled columns agree.
