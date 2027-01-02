# R.12 and R.13.3 — replay from the paid copies

Paper at f490388a8905af3ce8f8badea8637b0502dc5871. Lengths and tags
are read from the cited definitions. All equalities and counts are
exact. This specializes ReaderC2Count2752 to the projected_paths
interface and gives a count for the global version of #670.

## Canonical indexing and hypotheses

Use the notation of ReaderRow7Suffix2752, V the resulting concrete
population, n = Q − 6, Ω = V.P.space n, with V.memberTab installed.
For each usable ω obtain a tag b by usable_tag_of_fresh_some and
case analysis on gridTag. Both gridTag and gridObs ignore the two
halves. Further, gameAt evaluates slots only at some b, where it is
the physical slot of b regardless of b₀. Thus the active game g is
fixed by b. No fallback agreement argument is needed.

Use one PaidCopy per usable ω with these fields.

* member is the first projection of (V.P.link n).symm applied to
  the live ω. Its value is (V.P.flatten n ω).1.1, including the
  reserved prefix. Keep this original member with the lifted
  MemberTab. Do not substitute a fresh row into the old subtype.
* suffix is gridSuffix ω, head is V.obsHead at gridRow ω, tag is
  b and game is g. Use gridPrefix ω for paidAtom.

Unfolding gridObs and paidAtom now gives the same atom u. Assume
panelAgreement for these copies and a leaf family whose physical
trees coincide with their c.tree, where c denotes paidCopy. For
example use visible_opening from Transported for tree equality.
Only tree equality is needed from that lemma. Use projected P A for
the actual bids. This update preserves the tree and scan. Equivalently
take the final projection's own leaves with their own bid fields.

## Building the index before the population

One need not start with an inhabitant of ConcretePopulationSpec.
Fix the common paidBase input and selector, giving F and tg by the
abbreviations in ReaderConcretePopulation2752. Use the installed
decoder, freshness permutation and lifted member table. Fix the
prospective rows and let P be their plan at the trial sites as in
the definition of V.P. No back, projection agreement, physical
witness or source-count proof is needed to form this template.

Apply SignLogInstalledGridCount2752.ready_nonempty at P.aux and n
with tg.rep_tags. For Laws use law_of_facts on the four constant
raw/secret wrappers, supplying paidBase_ft, paidBase_fs, paidBase_fb
and paidBase_fo after introducing the ignored arguments. The
auxiliary product is inhabited by zero prefix, slot zero using
dk.hN, zero table and P.hasSpare. This gives an element of Live
for the template before any choice of desk. In particular there
is no need to infer inhabitation from the proposed tag count.

Take I = Member × Tp n with the lifted row type of the indexing
above. Project (P.link n).symm to its first and last fields. This
gives an inhabitant of I and is surjective, since given (t,d) one
may apply P.link n to (t,zeroTable,anySpare,d). For a prospective
tag family define the proposed label only on fresh rows with its
success proof. Every freshAtMember t has this proof by the argument
below. Equivalently use the first live element to totalize the label
off support once the fresh proposal has been supplied.

The copy indexed by (t,d) has exactly the fields of matchedCopies
with H = obsHead_fresh, G the active game of the proposed label
and suffix d. Indeed freshAtMember_head identifies the head,
liftedPerm2752_row the label, and Template.link the suffix. The
prefix for paidAtom is the prefix of t.val. Hence every live grid
index gives that copy, and every such copy occurs. For a different
prospective template on the same member type use its own link with
the same projection to I. Only the member and suffix are used to
index the tests. The ordinary service must still be computed on
the very rows used in the final run, including the winner update.

This proves the Nonempty premise of paidPaths_iff and justifies
using I for the pointwise signs, words, padding, frame and replay
tests. For population counts keep multiplicity. Each (t,d) has
one preimage for every pair of auxiliary table and spare, before
adding halves. The machine obstruction can depend on these fields,
so sum the obstruction indicators over that fibre.

## Supplying tree equality from #667

Suppose the proposal and observation fields are those of #667.
For the tagLeaf construction in Uniform2752NonceCleanTag, define
the TagRecord at b using its raw table, coin output and fibre
selector. For TagRecord.spliced use **shift S x**, where x is the
forward leaf table and S is the extra seed from b. This is only a
projection of b. The proposed tag and the table used for the count
remain unchanged. cleanTab_phiShift shows the projection gives
the same clean table as x, so the pair, carry and key of TagRecord
are unchanged from using x directly.

Take the member t above and y = freshAtMember t. By liftedPerm2752_row
this is matchedPerm2752 applied to gridRow. By matchedPerm2752_spec
and usability it is fresh. Evaluating tagRow and obsHead therefore
gives exactly the proposal and head at y. Its table is MemberTab.tab t
by liftedMemberTab2752 and stripPrefix. On this row the inverse
identity of #667 gives

    shift S x = spliceMsg (MemberTab.tab t) (dummy y).

This is precisely the unshifted splice in Uniform2752NonceMatchedCopies.
The raw and coin components are those of t by liftedPerm2752_raw
and liftedPerm2752_coin, since stripPrefix preserves both and the
proposal retains the coin index. The selector is the decoded one.
This proves the freshTag equality **on the rows used**. Avoid the
unrestricted decode premise of matched_alignment on dead rows.
Instead repeat its last step on y, using cleanTab_spliceMsg, to get
MemberAlignment for the usable copies. This formulation needs no
total choice of a live label on dead rows.

Now apply member_key from Uniform2752NonceTagTransport. It identifies
the public key including the case memberScan = none, where packetKey
still runs on the default pair. Unfold treeAt on c.tree and
PhysicalTag.tree on tagLeaf, then rewrite by the coin and key
equalities exactly as in the tree branch of visible_opening. Both
use the same padded compilation. Changing the desk leaves these
fields unchanged. This proves the tree premise from the proposal
description without ObservedRow, agreement of signing games or
equality of installed and posterior lookups.

## Replay identity

Let z(j) = c.path j. This is exactly the installed service path.
Indeed Template.expanded takes its layer, tree and labels at the
member above and its suffix at the last projection of link inverse,
which is gridSuffix. Unfold GenuineSource.template, SignedRow.plan,
source and prepare. The layer is the menu layer in paidCopy and
the tree is its tree. Labels agree with Desk.labels by elimination
on Empty. Use installedGridData_Δ when starting with GD.Δ instead.

For j : Fin n, write j' for the same index in Fin ((Q−2)−4).
Let p be the physical panel tag and o = c.lookup. Then

    p.walkViews pg a g u j' =
      observe (session o p.panel.back (z(j).1), z(j).2).

To prove this, unfold PhysicalTag.walkViews. Its opening is o by
paidCopy_lookup. Panel.suffix of the joined tape is c.tape. Indeed
joinTape_tail evaluates at 4 + j.val, while Panel.suffix uses
j.val + 4. Rewrite by commutativity and Fin.ext, then cancel the
word-to-Fin conversion with BitVec.ofFin. The service is therefore
c.target at the projected desk. Rewrite the tree and labels, then
use projected_paths at j.val, equivalently Copy.run_eq_on from
Matches. The outer observe and session are still present. There is
no shift of the **path index** by the reserved tape length.

## Reading off both index sets

On done the snapshot is none. On sign it is a sign. Neither belongs
to either set. At an ask q with prior history es, reduction of session
and observe gives an ask q with history

    history o p.panel.back es = es.map (record o) ++ pref p.panel.back _.

For q ≠ padding, cache_short gives the identical cache result.
At padding the prefix changes cache presence but isRow7FeeSnap
accepts padding independently of that result. Thus at the same index

* membership in row7FeeSet is equivalent to an ordinary unframed
  ask with q = padding or cached q es = none,
* membership in row7FreeSet is equivalent to an ordinary unframed,
  nonpadding, non-Form ask with cached q es = none.

For the second case Panel.strip_history followed by unpack_record
gives snapVisibleKey = (c.entries es,q). The tested word at
Suffix.idx j' is exactly the suffix word at j, converted to Answer
by joinTape_tail. In particular it is the tape coordinate even when
the ordinary rule fixes the actual reply.

Now send each natural index of r6ActiveSet to j' by its range proof.
ReaderC2Count2752 gives the first membership condition. In detail,
states is observe of the same run, First supplies an unframed Form
miss, Star supplies padding, HitMid and the quarter part of HitDQ
supply ring misses, and DeepEvent supplies a deep miss. The latter
two packet kinds have low byte 231. HitUp supplies a miss in actual
upper cells with low byte 0 or 4. These exclude the message byte 3.
The index map is injective by taking Fin.val. This proves h_step_count
under the stated replay hypotheses.

## A weighted count without hidden target indices

For each usable ω form a set J(ω) of pairs

    ((b,c.entries es,q), (c.tape j).toFin)

from the second ordinary membership condition. Let S(ω) be signal
on the **terminalCore** in h_vis_mark. This signal is already
independent of the halves and b₀ by the atom and game reductions.
No identification with historyCore is assumed.

For the obstruction O of ReaderMachineBudget2752 define m(ω) to be
the number of half pairs satisfying O at ω. Then the exact global
test there becomes

    sum over usable ω with ¬S(ω) and J(ω) missed by L of m(ω)
      ≤ 6 n |Ω|.

Indeed the mark condition is constant in the halves and is precisely
S(ω) or a hit in J(ω). Sum its complement times the obstruction
indicator over the halves first. This allows identical nonsignalling
clauses to be combined by **adding** their weights. Empty clauses
always contribute their weight. A key in L still has only the tag,
annotated history and query. It may not depend on ω, halves or j.

The concrete proposal, panelAgreement and the weighted
inequality are gaps. This proves neither a terminal signal from an
installed alarm nor the existence of an admissible target choice.
