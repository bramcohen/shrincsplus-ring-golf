# Which run can a padded word pay for? (6.2.2.13)

Fix a physical token with birth r and center history H(d) for
0 ≤ d ≤ 4, including its status after the last turn. Then

    Padded u w ↔ ∀ d ≤ 4, live r w d = true ↔ H(d).

The forward implication is liveCenter. Conversely suppose the
center test is true on day d < 4. The live test at d implies
r ≤ d, so the new-birth case at d+1 is impossible. By liveNext
the live test at d+1 holds precisely when bit d is false.
By stepTurn the center test at d+1 holds precisely when the two
turns agree. This proves the required bit test on every active
day. Omitting the endpoint would lose the last turn.

After naming the positions by a common finite type X, fix their
births. Any family of histories indexed by I with distinct
center profiles X → Fin 5 → Prop has pairwise disjoint padding
events. A word assignment decodes exactly one profile by live.
Hence the sum of the indicators times a common nonnegative
payoff is at most the unrestricted payoff. For signed payoffs
one gets equality with the payoff restricted to the image.
Distinctness is essential. Two identical all-live profiles on
one entering token both accept word zero and would charge it
twice. If histories have more data than their profiles, first
bound the total charge in each fibre of the profile map.
