# Physical observations conditional on geometry (6.2.2.13)

Fix the original draw a,r and at each block i choose any
duplicate-free exhaustive list xs i of BlockNames. Let F i be a
rational function on atoms. Set C i equal to the product over
the block names of 2 raised to minus their active day counts.
Then for independent uniform helper vectors v and target vector w,

    E[v,w] ∏ i (C i * F i (blockAtom a[v] r[w] i))
      = ∏ i E[y,t,z] (∏ u, 1[Padded u (z u)]) *
          F i (foldAtoms (fun u => rankAtom i t (y u) (born u) (z u)) (xs i)).

The expectation at right includes both factors. Here y and z
give independent block digits and four-bit words per original
name, and t is one shared target digit for the block.

For fixed vectors push the original list through rankNames and
pull each word assignment back along its inverse. The transported
list is still exhaustive and duplicate-free. When all original
padding tests pass, rankPadded and rankObserved turn observedBlock
on the new list into the required fold on the old list. Otherwise
the indicator product is zero. Average in z, using paddingProduct
to obtain C i. Finally apply blockAverage to the resulting tests
on the original fixed names. Its injection is needed only within
a block. No distinctness across blocks is used.

This equality permits functions of the observed mask and final
center count. It does not, by itself, allow a choice of F, a
tariff, or a placement made after seeing v,w.
