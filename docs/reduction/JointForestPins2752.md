# Forest occupancy survives actual terminal substitution

Define Guarded k f a r by requiring Support on the date-44 difference
of every helper f i relative to r. Then

    forcedGuarded (S : Source k q) (c : Case) (u : Trace11)
        (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
        (f : RosterFor q u z.2) (a : Bucket q) (r : Ticket)
        (nz : forcedDraw S c u z t f a r ≠ 0) : Guarded k f a r

First prove this on the changed draw. A nonzero fixed term supplies a
description of nonzero mass recording f. Each left index belongs to the
center list, so its difference is zero. Each right index belongs to the
guard list. By paidOrder, guardGrowth and activeMask its mask is nonzero.
Affects therefore holds and touchSupport supplies Support. Substitution
preserves all sites through date 44 by drawSite, so the differences
on the original draw are identical.

Let forestSeen p w t A require each marker of A to be occupied in the
forward outer frame at t+2. For z' = putCols k f (a,r) tag the identity is

    forestPins (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket)
        (tag : Pins J) (ok : Guarded k f a r) (t : ℕ) (lo : 36 ≤ t) (hi : t < 44)
        {A : EndTree.Term} (inF : A ∈ EndTree.forest (44-t) (1-(Event.turn r 43).toNat)) :
      forestSeen (Event.tapes k z'.1) (Event.path k z'.2) t A ↔
        forestSeen (Event.tapes k a) (Event.path k r) t A

The outer root and side agree by preservation of the target site and
turn at every t below 44. By forest_age the marker day is at most 45.
On earlier days all helper sites agree. On day 45 unchanged helpers
agree as well. A changed label is in the roster and cannot witness
the marker on either side by forestAway and forbiddenSupport. Thus
even the witness relation is unchanged, before taking the existential
or counting occupied terms. This handles the only marker day beyond
the 44-turn core. It does not freeze the chosen placement or date.
