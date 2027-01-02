# Literal §5.4 application for R.13.2.2

Checked by source comparison of 28f7162994 and f768d4ac04 against
ReaderMeasureMask2752 and ReaderForwardLeaves2752 and the normalized
Uniform2752NoncePaidBase at 1fbd8afc18. Exact constants by definition.
Transcription guide, without elaboration.

Fix input : ShrincsGolf.Input legacy2752.sizes .sign once outside
the construction, along with a,Q. In the paper namespaces use

    let D := PopulationScope.domain a Q
    let hb : Bank.book ⊆ D := PopulationScope.bank a Q
    let C := Uniform2752.Reader.PaidCylinder.paidBase hb input
    let F := LogRows.failure hb C
    let tg := tagInputs2752 D
      (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel
    let T := tg.T
    let good := fun h : Tables D => decide (usable (LogRows.decisions hb C h))

Bind sel before tg on (forwardLeaves D hb C).2.2.LiveLeaf
(fun k => usable (F k)). These four constant functions are precisely
those of LogRows.failure. At a leaf with key (r,sk,x) rewrite by
LogRows.at_key hb C r sk x. Apply the same C inside the kernel,
the Carry construction and every failure test. The normalized module
is an additional dependency beyond 752b4c1cab. Update the selector,
panel type and all dependent fields of ConcretePopulationSpec together
where they still use paidFocusedCalls applied to bank inclusion.

For b a base ticket pair, write r = b.1.1. The old subtype is
the eligible-bit-l tag tickets times Tables D times Fin dk.N.
The uniform independent forward table and at_key give the fraction
tableCount l / card (Tables D) of tag tickets (sum the remaining
raw and secret prior to one). Multiply through before casting back.
Do not fix the tag raw by b, which fixes a different ticket.

For the fresh subtype, project by Prod.fst on X. In projected_count
use raw r and table h, then sum ker_seed_salt_mass over the full
salt function type. Its positive cardinal cancels, giving precisely
decoded_seed_card r h y. Apply the f768d4ac04 signature as

    dk.shifted_table_count r Prod.fst (phiShiftEquiv D book)
      good l (fun h y => decoded_seed_card r h y)

with all ambient parameters of decoded_seed_card in scope. Here book
is the quarter inclusion from hb in the statements note. The shift
depends on the decoded seed at the ORIGINAL table. No uniformity after
conditioning on the shifted table is needed. The fresh equivalence
forgets the fixed base and keeps (tag,(h,slot)). Its inverse inserts
(tag,b.1,h,b.2,slot). Multiply the result by card (Tickets T.p)
and reassociate to obtain exactly the old count. Compose the two
equalities for same'. Restrict stripPrefix on each side, multiply
by card (Tp (min 4 (Q-2))) and use same' for same_prefixed.

Verdict SOUND for both statement revisions, including the two added
count signatures. The tag ticket factor belongs outside shifted_table_count.
This fixes the application in the original paper. It supplies no
slotwise invariance under later mask overlays.
