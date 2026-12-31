# Restore the installed gate dependency

The two historical probes 5efca5964 and c8962d076 share the same
missing ReaderPopulation import in Uniform2752NonceDirectGate.
Both probe roots are present in their descendant 4bd0292a0.
Replace that import with Uniform2752NonceInactiveRead and retain
SignLogA5Offers2752. The relevant supplier contract is

```lean
theorem readFamily (q : Query) (mem : q ∈ D) (k : Fin 4)
    (c : ((d.four S h) k).C) (dec : ((d.four S h) k).decode q = some c)
    (ps : ((d.four S h) k).Presc c) : H q = ((d.four S h) k).word c
```

The included section hypotheses are the attachment and the
agreement outside free queries. Specialize the family to 2 and
the cell to the query with its membership proof. The decode
equation follows from the positive membership branch. The recorded
predicate supplies the last argument. This is precisely the
existing first case of DirectGate.read. The same dependency
chain reaches ReaderInstalledRoot2752 for upperRead and
ReaderInstalledRead2752 for Keeps. The gate and query proofs
and all four historical root statements stay unchanged.

The source graph after substitution is acyclic. ReaderPopulation2752
contains aggregate population results, and selecting it by the
similar filename alone would not supply readFamily. This correction
does not alter a measured input in WritingPlan2752. It is a source
repair without a new timing or compilation claim.
