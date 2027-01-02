# The four installed Reader acceptance tests

Use the row decisions at a supplied table Y and paid call data C.
This records the acceptance calculation of PR #678 independently
of the choice of normalization and the origin of Y.

Let Top, Suffix and Branch be the W propositions from Ut₀, Us₀
and Ub₀, evaluated at the projections of p and Y. Define Exit
as (Uo₀ hb C).exitOne at (Uo₀ hb C).t p Y and
(Uo₀ hb C).nb p Y. Then

    acceptedAt (decisions hb C Y) p ↔
      ¬ Top ∧ ¬ Suffix ∧ ¬ Branch ∧ Exit.

Indeed acceptedAt complements membership in the union of the
four failure fields. Replace each of the three upper memberships
by its row W using mem_field_top, mem_field_suffix and
mem_field_branch. By mem_leafField, leaf membership holds exactly
if the three failures are absent and OwnerRow.W holds. OwnerRow.W
is ¬ Exit. The three absences are already required, so together
the four complemented memberships are exactly the stated conjunction.

The negation of acceptance is equivalently

    Top ∨ Suffix ∨ Branch ∨ ¬ Exit.

This follows by classical propositional logic, with the positive
exit predicate kept on acceptance. For the actual Uo₀ row, the two
place projections in exitOne are p, so Exit is equivalently
C.ownerExitOne at the carry of the row and the leaf block of Y.
This reduction applies whether rec0 supplied the carry or the
definition used its default.

Consequently the local PrefixTests at this mask can be assembled as
follows. Take the actual index, salt, pick and Earlier from winnerOf.
Use the conjunctive form at the winning place and the disjunctive
form at each earlier pick. These hypotheses are precisely the
physical comparisons in PRs #682–683. They are not conclusions of
the membership calculation.
