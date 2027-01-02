# The four exact mask subtractions (6.2.2.13)

Let xs : List (Fin 16 × Nat) be the weighted observations. For a mask i
define mass xs d i by adding each weight whose mask j contains i and
agrees with i under bit mask d. Define tab f = (List.range 16).map f.

    theorem invert (xs : List (Fin 16 × Nat)) :
        pack (tab (mass xs 0)) = some (tab (mass xs 15))

There is no positivity or distinctness hypothesis. At d = 15 agreement
is equality on masks below 16. At d = 0 this is precisely the subset
law. In particular a weight can be the packed survivors polynomial
of one observation, reduced to its first after+1 coefficients before
summing. Reduction after summing requires a separate carry bound.

For (d,b) = (0,1), (1,2), (3,4), (7,8) and i below 16 the split is

    mass xs d i = mass xs (d+b) i +
      (if i &&& b = 0 then mass xs d (i ||| b) else 0).

Indeed i requiring b already forces it present. Otherwise split by
presence of b in j. Requiring it leaves agreement on d unchanged. Check
this partition on four bits independently of weights and lift by list
induction. The new index remains below 16. In the actual pack step,
zipIdx therefore supplies these two operands at every position, the
all guard succeeds by the split, and Nat subtraction returns exactly
the new mass. Chain the four steps. No per-book data or rank generator
is needed for this proof. Forecast one or two modules, 3.26 to 6.52
CPU seconds by the census proxy, pending queue measurements.
