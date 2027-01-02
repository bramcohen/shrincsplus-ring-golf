# RL-04. The canonical raw payment is a finite test

Work in InteriorFold.Joint.History. For arbitrary k,q,c,prev put R =
bandRates k q c, l = jointLedgers k q c prev, a = l.data q c and
N = canonicalNeeds k c prev R. No case support or date assumption is
needed. The statement is

```lean
theorem canonical_raw_iff (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) :
    let R := bandRates k q c
    let a := (jointLedgers k q c prev).data q c
    Dated.RawPaid c a (canonicalNeeds k c prev R) ↔
    ∀ b < 11, ∀ x ∈ a.flags b,
      ∀ p ∈ (0,x.plain)::(Dated.flagSrc c b x).locals,
      ∀ n < Gather.size p.2, ∀ h ≤ p.2.l, ∀ m : Bool,
        Fits (upperPair k c prev R b x.f p.1 n h m)
          (Dated.rawFee a.den h m p.2 n)
```

For each listed matrix prove p.2 = opMatIn k c prev R b x.f p.1.
The two maps generating the flags overwrite only mix and the stored
label, with the latter equal to the argument of ops. The plain case is
mode zero. In an emitted local, write j = c.2.2 and day = 4*b+l' with
l' < 4. Then d = day-j is between one and six inclusive even in the
triple case, and j+d = day. The quotient by four is b and the remainder
is l'. Hence mode d decodes to force zero and free 2^l'. Mode d+6
lies in 7 through 12 and decodes to force l'+1 and free zero. This
second matrix is emitted only when the corresponding site is nonzero.
The calculation also covers the boundary offsets d = 1 and d = 6.

For any mode, outside the displayed window for opMatIn, aCore vanishes.
Each summand of the quiet and loud sums vanishes because its entering
index equals n by membership in the filter. Thus upperPair is the zero
pair. The actual matrix equality puts rawFee outside the same window,
where it is the zero allowance. All three Fits inequalities then read
zero at most zero.

Finally Cross on the canonical singleton is exactly Fits for that pair
against the allowance, by testing its unique two members in one direction
and substituting both equalities in the other. Restrict to the finite
window in the forward implication and use the zero calculation elsewhere
in the reverse implication. This leaves all in-window comparisons open.
