# Reading the first price (6.2.2.12)

Given a rate certificate h, a positive unit and a flag f below 8, form
F from the two components of (rates K P I).front.getD f (0,0).
For a first role at slot t with t.val = I.j and age i : Fin 9 assume
I.triple = true → i.val ≤ 1. Then, writing s for its date,

    site K I v s (I.j/4) f false / K.u ≤
      if s ≤ 4*(I.j/4)+10 then (F.early : ℚ) else F.late.

Indeed s = I.j+1+i.val lies strictly between I.j and stop I. The
nontriple upper endpoint uses i.val ≤ 8. For triples the additional
hypothesis is essential, since age 2 already hits the excluded endpoint.
Apply Cert.front and use s < cut I iff s ≤ 4*(I.j/4)+10.

For all natural c,e the exact pricing identity is

    firstPrice F.early F.late c e = (F.rate c e : ℚ).

The cast of natural truncated subtraction x∸y equals max 0 (x-y)
by the two possible orders on x,y. Apply this at both endpoints,
keeping c∸e inside the second cast. Cast the outer maximum and
collapse the duplicate zero by associativity and commutativity.
Thus discountedMass uses exactly the rate indexing mixAt, even
when e exceeds c or both endpoint differences are negative.
