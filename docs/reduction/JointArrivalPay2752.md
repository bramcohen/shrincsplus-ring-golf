# Paying the actual Core.weights lists (6.2.2.13)

Let D = Fin sites.length, p j = sites[j]/K.u in the rationals,
P = sites.foldl max 0 and B = K.b. For a law lookup L taking
encoded day and exponent to a rational define

    charge K L row = (row.map fun (d,i,x) => L d i * (x/K.den : ℚ)).sum.

Fix i < K.arrivals and Scale K. For any nonnegative
w : (Fin (i+1) → D) → ℚ and ordering permutation σ xs assume

    ∀ j : D, L (j.val+1) i = Arrival.forced B w j.

Then the left side of Arrival.law_bound at p,c,w,σ is bounded by
charge K L (freeRow K sites c i). For the compulsory case take
w on Fin i → D and L force i = (∑ xs, w xs)/Arrival.divisor B i.
The left side of Arrival.compulsory is bounded by
charge K L (forcedRow K sites c force i). These statements permit
zero weights on strings containing unsupported days. In particular
when using supported strings, extend w by zero before applying
either result. The free empty row [(0,0,K.den)] pays L 0 0 exactly.

Proof. The list maximum dominates each coordinate by induction on
the fold with arbitrary initial value. Divide this inequality by
the positive K.u. Rewrite the compulsory singleton by compulsoryNet.
In the free row insert the filtered-out dates first. Their adjusted
numerator is zero, hence so is their charge regardless of L. The
indexed site list is ofFn (fun j => (sites[j],j.val)) by list
extensionality. Convert its charge to a sum over D. Substitute the
lookup equations and extraNet, and reassociate each term. Apply
Arrival.law_bound. No permutation-invariance assumption on w or
strict positivity assumption on the sites is required.
