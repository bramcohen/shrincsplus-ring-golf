# Reading a suffix of an HT3 column

Work at fixed hash h, coefficient list co and leaf f. Write table(es) j
for es.getD j 0. Set

    F h f j es k X = chainNodeOf (h (Top.stepQuery f j k es X))
    Y lf = table (Top.endpoints lf)

For lf = evalWithAnswerFn h (Top.leafMarks f co), prove

    ∀ j < 22, ∀ k < Top.width j, ∃ es,
      Agree j (table es) (Y lf) ∧
      SuffixRun (F h f j es) k (Top.width j - 1 - k)
        ((lf.getD j []).getD k 0) (Y lf j).

Here Agree is pointwise equality below j. The intermediate table es
is the actual list of endpoints seen by this column. In particular a
folded column never needs a hypothesis equating future endpoints.

## One column

Let M be the evaluation of Top.chain f j es st n X. It has head X.
For k ≤ n the suffix from M[k] runs from st+k for n-k steps and ends
at M.getLastD 0. Induct on n, generalizing st, X and k. At n = 0
the list is [X] and the suffix has zero steps. At n+1 the evaluator
returns X :: T, with T the evaluation for st+1, n and F h f j es st X.
T has a head by the same recursion, so its last element is the last
of the cons. At k = 0 unfold SuffixRun once and use the induction
hypothesis at index zero of T. At k = i+1 use it at i, since
st+(i+1) = (st+1)+i and (n+1)-(i+1) = n-i. This includes a disclosure
of the endpoint itself.

## Several columns

For the evaluation L of Top.chains f co n c prefix, assume
prefix.length = c. Carry a single final table Y with

    Agree c (table prefix) Y
    ∀ i < n, (L.getD i []).getLastD 0 = Y (c+i).

Every i < n admits an es agreeing below c+i with Y such that L[i]
is the evaluation of Top.chain at column c+i, offset zero, length
Top.width (c+i) - 1 and startOf co f (c+i). Induct on n. The empty
case has no index. For column zero relative to c take prefix. For a
successor index recurse on the tail with the first column's endpoint
appended to prefix. Appending preserves each earlier lookup and the
new lookup at c equals Y c by the second invariant at zero. The tail
invariant is the same equation shifted by one.

Start with c zero, empty prefix and Y lf. The last-element invariant
is the lookup equation for map getLastD, also true off the end since
[].getLastD 0 = 0. Combine the two inductions and rewrite the final
endpoint by that equation. Specializing co to the coefficient list
in HT3Coeff.idealLeaf gives the same lf as TopRun.output.
