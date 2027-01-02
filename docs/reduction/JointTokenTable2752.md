# Five starts and the complete mask table (6.2.2.13)

For a single token let pairAt xs i be the pair of mass (counts h xs)
0 i for h = 0 and 1. Let profile T w i be the five pairs for starts
0 through 4 paired with multiplicity w. These are symbolic definitions,
not the proposed kernel implementation.

    theorem singleEval (xs : List Atom) (i B : Nat)
        (h : ∀ x ∈ xs, x.2.1 ≤ 1) :
        evalAt B i xs = (pairAt xs i).1 + (pairAt xs i).2 * B

Induct on the list. A degree-zero head adds just its selected weight
to the first count, a degree-one head adds only to the second.
At B = 1 the sum is at most the weight of xs by the zero-one selector.
At B = 2^stride the right hand side is exactly the factor evaluated
by the table. Use getD at r ≤ 4 on the map over List.range 5.

Now fix a list l of target identifiers with multiplicity w t and
a single-token observation T t r at each start. Assume positive
n,k,N,after, M.force ≤ 4, total multiplicity n, each T t r of weight
at most 16*n and degree at most one for r ≤ 4. Then

    masks K (groups (fun _ => l) (fun i t => profile (T t) (w t) i)) M =
      some (ideal K M (fun c m => trim M.after
        (l.flatMap (fun t => block M (T t) (w t) c m))))

Apply wordTable to precisely those blocks, with an identical
partition for every required subset. The sum bound implies each
multiplicity bound. The forced pair size follows at B=1. Sum
blockWeight over l by induction and use the total multiplicity.
The product equation is blockEval using singleEval at the stride
base. Thus the computed packed table is correct for any collection
of rank observations satisfying the two elementary token bounds.
