# Rounded fields before the nested lookups (6.2.2.13)

Let Raw be List (List (List (List Nat))). For a bank R : List Raw
define stored s R by four nested maps of the encoder
E z = (encode s (lanes z), weight (lanes z)). Use the same
four defaulting lookups as cell, in order w.1, c, w.2.1, h,
on R with [] at every level. Call this rawRead R c h w.

    theorem lookupStored (K : Consts) (C : CoreIn) (R : List Raw)
        (c h : Nat) (eq : C.tabs = stored K.field R) :
        LookupWords K C c h (rawRead R c h)

Mapping f over any list commutes with getD if the new default
is f applied to the old default. Prove by induction on the list
and index. The first three maps send [] to [] and E [] = (0,0).
Thus the lookup conclusion is unconditional even on omitted days,
out-of-range entrances and unsupported exponents.

Construct rawIdeal K M X with the same three nested ranges as ideal,
returning the rounded field list z from price before either fold.
Then ideal K M X = storeOne K.field (rawIdeal K M X) by map
composition and lanePrice. In particular rankTable gives the
hypothesis for each actual represented table, while [] represents
an omitted table. No further proof of carry safety is needed at
this interface because the combined guard in cellFields suffices.
