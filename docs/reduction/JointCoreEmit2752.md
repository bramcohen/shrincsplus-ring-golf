# Inverting the two core loops (6.2.2.13)

Let F x be a Boolean-independent proposition with a decision procedure,
and A x a list. For any initial list u the Option fold over xs which
appends A x if F x and fails otherwise succeeds with v exactly when
all x in xs satisfy F and v = u ++ xs.flatMap A. More generally the
same equivalence holds when each iteration itself has this success
specification. Induct on xs. Split the head step on none or some.
In the first case F at the head would give success on the indicated
append, a contradiction. In the second use the specification to
substitute the new accumulator, apply the induction hypothesis, and
reassociate append.

Apply twice to core K C = some out. For each c in range C.k take
the actual truncated rows, then each h below min (c+forced+active)
(C.after+1). The head predicate is the strict field bound on cell,
and the appended list consists of each nonzero word tagged 0 then
1, retaining c and h. Thus every in-range cell has a strict bound
even if both words vanish. If C.tabs = stored K.field R, apply
lookupStored and cellFields at each such occurrence. Replace each
emitted field vector by tab of the corresponding bag coefficients.
The suppression tests can remain on the packed integers. A zero
word has zero fields by shifts and modulus, hence the same list of
zero coefficients on the specification side. This list equality is
suitable for crossOccurrences without any injectivity assumption.
