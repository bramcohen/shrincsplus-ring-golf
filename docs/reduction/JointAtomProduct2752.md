# Independent observations at one fixed target (6.2.2.13)

For x,y : Atom write combine x y for the intersection of their
unresolved masks, the sum of their degrees and the product of their
weights. Write cross xs ys for xs.flatMap (fun x => ys.map (combine x)).
There is no deduplication. Put evalAt B i xs = mass (emit B xs) 0 i.

    theorem crossEval (xs ys : List Atom) (B i : Nat) :
        evalAt B i (cross xs ys) = evalAt B i xs * evalAt B i ys
    theorem crossWeight (xs ys : List Atom) :
        weight (cross xs ys) = weight xs * weight ys

For any score that multiplies under combine, the sum of scores of
the product list is the product of the two sums by distributivity.
Apply this to weight, then to the score hit(mask,0,i) * weight * B^degree.
Requiring i inside the intersection is equivalent to requiring it
inside each mask. In the forward direction intersect the equality
again with either operand and simplify by idempotence. The converse
uses associativity. Powers multiply by addition of exponents.
Only the subset selector (d=0) is multiplicative in this way.
At d=15, exact equality to 0 holds on the intersection of masks 1
and 2 but on neither operand. Thus the inversion must come later.

For k copies of a token, start with [(15,0,1)] and iterate cross k
times. Either evaluation is the kth power (i below 16 for evalAt).
The four-bit full mask contains every admissible requirement. Use
this product only for independent tokens **at fixed target**. Sum
over target afterwards.
