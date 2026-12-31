# Named positions and the visible table (6.2.2.13)

Fix block b, input M, a finite name type X and lists fs,cs of
compulsory and entering positions. Fix es : Fin m → X and require
xs = fs ++ cs ++ List.ofFn es duplicate-free, |fs| = forced M.
For each d : Fin m → AllowedDay M take a birth function R d on X
equal to M.force on fs, zero on cs and (d i).val+1 at es i.
Unlisted names may have arbitrary births. For every atom test F,

    sum over the trimmed rankTable list of F
      = n*(16*n)^(forced M+|cs|+m) *
        avg t, ∑ d, avg y, avg z,
          cutTest M.after F (foldAtoms
            (fun x => rankAtom b t (y x) (R d x) (z x)) xs).

Here n is the block radix. Apply trimLaw, then datePrefix at
each t. Apply freshRank to the right at fixed d. Split nestedObs
over the two concatenations. The two constant parts simplify by
nestedSame. For the extra list, nestedObs depends only on the
ordered list of functionals. Mapping digitObs at R d over
List.ofFn es and mapping the date law over List.ofFn d are equal
by List.map_ofFn and the birth equation at every i. The dates
may repeat even though position names cannot. Equality of the
nested observations proves the formula. This identifies the
table before any upper bounds on selected physical histories.
