# Locate the two tags in the actual matrix entries (6.2.2.13)

Use localFee and matrixCap of JointCrossSum. Define gate n h m c j t a
to be a when c=n, h=j and t=m.toNat, and the all-zero allowance
otherwise. Write scaled den x = (x : ℚ)/den. For tag t ≤ 1,

    localFee den n h m (coreParts mk M (c,j,t,row)) =
      gate n h m c (min j M.l) t
        ⟨scaled den (ab.1*s), scaled den (ab.2*s), 0⟩

where ab is the actual matrix split and s = mk.ratio^(j∸M.l)*mk.scale.
For the tail let p = (M.sites.foldl max 0) ∸ mk.u*c and let e be
the sum of coeff * p^degree over terms in the order of the code.
Then

    localFee den n h m (tailParts mk M (matrixCap M) (c,j,t,terms)) =
      gate n h m c j t ⟨0, 0, scaled den (matrixCap M * e)⟩.

The core uses the true exit before folding. The tail is already
folded. First reduce a singleton localFee to its rates on matching
entrance and exit and zero elsewhere. In the two cases for t, units
3t,3t+1 occupy the first two fields of precisely that tag, and 3t+2
the third. The other triple is zero. This proves both statements
on singleton contributions. An omitted core contribution has both
coordinates zero, and an omitted tail contribution has e=0. Hence
the same equalities hold even for empty contributions. No positivity
of the denominator is needed for these list equalities.
