# Eliminate failure in the computed mask table (6.2.2.13)

Let F be the forced indicator, N the extra count limit (one for
empty support), s the stride of Core.masks and W = 2^(s*(after+1)).
Fix profiles P. For each profile v define S(v) as its multiplicity
times the forced factor, E(v) its entering factor, A(v) the sum of
arrival factors over supported days, all evaluated at 2^s.

For c < M.k and m < N require atoms X c m with weight sum below
2^s. Assume S(v) < W on each profile and the following list identity,
indexed by the required mask and using each group's profiles.

    [∑ v in group, (S(v)*E(v)^c*A(v)^m) % W | group in P]
      = tab (mass (emit (2^s) (X c m)) 0)

Call this condition Presented K P M X, including the two bounds.
Let ideal K M X be the nested map over c,m,h in the order and
ranges of Core.masks. At h compute tab (mass (counts h (X c m)) 15)
and use exactly the original denominator, scaling, ceiling and
field shifts, with no failure branches.

    theorem maskSound (K : Consts) (P : Profiles) (M : MaskIn)
        (X : Nat → Nat → List Atom) (ok : Presented K P M X) :
        masks K P M = some (ideal K M X)

Proof. At address c*N+m apply foldEntry at zero and gridEntry for
each profile. This gives the displayed list, hence maskTotal gives
the direct vector and the total guard at every h. Use the same
direct vector for all h by injectivity of some applied to the pack
identity. Rewrite each guarded branch by the true equality. An
induction on a list shows mapM returns some (map f) whenever the
corresponding values are some (f i) at every member. Apply this at
h, m and c. This theorem separates the rank word identity from
execution of the table code. It does not assert that the specific
profiles have that identity.
