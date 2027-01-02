# Visible opening on the shared seeded population

Use the population at e10d6bbd35f734f994aa23237de42f044e8fbfa6 and
the coordinates of ReaderJointCarrier2752. Fix the signing input and
the common paidBase. Let S be seededSharedPopulation, T be seededTags,
R be Fin (decoded a Q input).N and D be domain a Q. Use S.memberTab.
All members below are SeededMember a Q input.

## Exact copy and decoded record

For a member t and suffix s : Tp (Q - 6), put e = movedRow a Q input t
and b = seededPaidTag a Q input b₀ t. Use the following PaidCopy.

    ⟨t, s, b, obsHead a Q input e, seededGame a Q input desks b₀ e⟩

For a live grid copy i, take t = indexAt S.rows Q (sites a Q) S.back
⟨i.1, live⟩ and s = gridSuffix T a D Q R S.P i.1. The reserved
prefix for this index is gridPrefix T a D Q R S.P i.1. The
equation used by seededShared_gridTag identifies e with the image of
gridRow under matchedPerm2752. Thus the copy has the head of
S.obsHead on i and its tag is the exact option returned by gridTag.
The suffix and reserved prefix are the two tape factors in gridObs.

The decoder equation to use for every member is

    let e := movedRow a Q input t
    let b := seededPaidTag a Q input b₀ t
    (seededRecord a Q input b).spliced =
      spliceMsg (shift a Q (rowValue a Q input e).1 e.2.2.1)
        (rowValue a Q input e).2.2.2.1

Apply seeded_record_spliced to seededPaidTag_selected. Its proof
first obtains the actual normalized target from proposal_eq_some_iff.
Then physicalTarget_splice commutes the upper undo with the message
splice, and physicalTarget_shift restores the ordinary quarter
shift. The target table for this equation is the spliced record on
the actual tag, with the original selector and coin projection.

## MemberAlignment and ObservedRow

For any indexing type I and maps t : I → SeededMember a Q input and
s : I → Tp (Q - 6), take xs i to be the copy above. The installed
declarations to supply are

    MemberAlignment Q xs (seededRecord a Q input)
    ObservedRow S.d Q xs
    VisibleOpening S.d (bank a Q) Q xs
      (tagLeaf (seededRecord a Q input) desks)

For alignment, apply seeded_record_alignment at e and b using
seededPaidTag_selected. Compose its first equality with movedRow_raw.
In its second equality e.2.2.1 reduces to MemberTab.tab t:
freshAtMember strips the reserved prefix from the lifted permutation,
which only changes the row, and the table is stored before the tape
coordinate. For the third equality, coinAt ignores the prefix.
Regard the coin evaluated at e as the coin evaluated at
liftedPerm2752 applied to t.val. Apply liftedPerm2752_coin to
recover the original member coin. Both reductions are definitional
when stripPrefix is unfolded.

For ObservedRow take the start and game projections of
seededShared_row_fields. Its row is directRows S.d (bank a Q) t.
The definition of directRows preserves the salt and game of
S.d.row t, so the projections have the required type. Apply
tag_opening to these two results. Its packetKey and tree equalities
use the clean record and the actual compiled row. The lookup in
VisibleOpening is assembled from the installed game and full-salt
start projection and the posterior digest table. The equality of
that digest table with Signing.digest requires the separate installed
dispatch and lookup proof.

## Choosing the desk at the same copy

For any two desk maps p and p', seededGame with p and p' agrees
at every e by reduction. Slot.selected reads only Slot.input.
The some slots project PhysicalTag.v, which for either desk is
quietScan (seededRecord a Q input b).carry. The selected tag
expression is identical on both sides. Also optionsAt reads just
Slot.input. Hence the posterior rows can use a preliminary desk
map while solving the visible-service tests and be evaluated
with the resulting desks for the same head, game and ordinary
copy. The changed service remains the service assigned by the
selected desk. This gives the game and option transport needed
when the test supplier chooses the desk.
