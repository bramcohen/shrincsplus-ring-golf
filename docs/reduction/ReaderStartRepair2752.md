# R.12 — pin the source before ordering

Definitions checked at 8d620b04119ddb59f280c9aecfd4ba244a2cfd93.
Numerical constants below are measured from the indicated Lean definitions.
Use the concrete posterior of Carbon3PosteriorKernelR13 §3, including
its full salt field, and the tag carry in ReaderTagLeafProjection2752.

## A source without a panel dependency

For member t put e = (stripPrefix (liftedMove2752 t)).1, omitting
fixed arguments. Decode the slot **of e** with its own raw table and
ordinary table. Write saltE for the salt field. Use b? = tagRow_fresh e.
For b? = some b define

    v = quietScan (carry b)
    gB = (Slot.mk v quietProof none).selected
           (F (T.tagKey b)) (hu b (T.tag_live b))

where quietProof is the quietness proof used by ReaderLeaf.physical.
Use the same implicit arguments as gameAt. The service is absent
by construction. For none retain the old game. In d.row t replace
signing.salt by saltE and signing.game by this game, leaving all other
fields as given. Call the result dPin and take

    Wpin = winnerOrdered input dPin f hb Q.

Do this before computing Wins and the reached catalog. No update to
winnerData is required. The initial pin does not change seed or the
ordinary table, so the ordered cache and quarter exam are unchanged
by the argument in ReaderWinnerOpening2752. Recompute the winner
predicate and catalog for dPin. Their old values are not assumed.
The same saltE must be used for the fresh gate in R.14.1, including
its genuine writes. No preexisting hfix is required to choose it.

## Start and game identities

For the grid member identified by flatten, liftedPerm2752_row gives
e = matchedPerm2752 (gridRow ω). Consequently obsHead_of_perm and
gridObs give exactly starts saltE in the first projection. This is
also the installed signing start by the W projection. At the run
level apply saltFull and starts_eq to the installed completion,
using Keeps, the key identity and coverage of saltQuery sk m.
Thus the same value is baseOf (tailEntry sk m) H for each message
in that completion. This last interpretation requires those coverage
and completion facts. It is unnecessary for the row identity.
Pinning only the low 92 bits would suffice for starts but would
leave the other bits unaccounted for in the physical count.

For any gridTag = some b, tagRow_of_perm identifies b? with some b.
For every b₀, slots b₀ (some b) is the slot of panel b. By
Uniform2752ReaderClock.slot its input is v. In
Uniform2752ReaderCharge.selected both the strong and wide branches
read only this input and the same failure data. Thus gameAt equals
gB by unfolding, with proof irrelevance for the witnesses. Neither
the service nor b₀ occurs in this calculation. This is why gB can
be chosen before the desk.

## Exact consumer check

The remaining digest equation on tagged copies is, for every (r,m),

    (pick (mark pair) y).bind
      (fun p => if held Wpin.accepted p then some y.toFin else none)
      = dec y

where y is the ordinary message reply, pair is the installed scan
pair with fallback, and dec is the posterior decoder. Here
Wpin.accepted is evaluated at the member. Use the actual trial
reply in Signing.digest after proving message_eq. Equality of this
digest with the second component of gridObs plus the two identities
above gives equality of openings by congruence. The digest equation
is a gap. Membership in the posterior fiber only fixes its framed
reply. It does not identify Wins with the decoder test.

For ReaderInstalledSuffixBill2752.h_suffix_fee fix a usable tagged
copy and arbitrary b₀. Rewrite g and the start component as above.
Under the digest equation the signing step in the suffix induction
of ReaderTagLeafProjection2752 now uses the same opening. It still
needs P consistency for the recomputed reached catalog. Under the
remaining tree, tape, W, action and balance premises of that note,
sum the step inequalities to obtain exactly rowFee ≤ s.rateSum g u.
For h_suffix_hit start with a tagged copy and η_ev. There is no
usability binder here. Use the contrapositive of idle_of_unusable
to obtain usability from the tag before applying the same comparison.
The designated mark or entry signal gives s.marked g u under the
mark coverage premise. The empty suffix still requires an entry
signal if η_ev holds. These are conditional reductions. Neither
consumer follows from start pinning alone.

## Separate Calls D integration gap

Use a shared base with the fields of Uniform2752ReaderCylinders.Projections:

    ht3 := LogRows.topCyl hb
    ht2 d := paidLayer (0,0,0,d) .ht2
    ht1 s := paidLayer (0,0,s) .ht1
    ht0 b := paidLayer (0,b) .ht0
    ownerExitOne := fun _ _ _ => False

Use ReaderTopCylinder2752 for topCyl and ReaderPaidCylinder2752
for paidLayer. Pass paidFocusedCalls base input everywhere, with the
same input used by offerInputs. Only ht3 survives from base. The
owner field is overwritten by focusedCalls, so the dummy predicate
is never a claim about an actual exit. Use Ut₀ hb C and analogously
for Us₀, Ub₀ and Uo₀ as in reader_ft through reader_fo. The current
population application to hb alone must be replaced consistently,
including tag, selector and billing types. Lean elaboration of this
wiring and agreement with the actual top and owner observations
remain gaps. This paper makes no build claim.
