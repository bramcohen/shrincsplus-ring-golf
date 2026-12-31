# Omit seven terminal owner proofs and their exclusive support

Source slice at 85b47ba45 for 3.1.1 and adjacent SignOwner.
Keep the full development on the working branches. The proposed
omission applies only to a submission with no required root in
the following set. It is independent of ReaderCachedCut2752.

## Terminals and scope

The seven files at the ends of these paths are SignMenuWinnerLinks,
SignOwnerMatchedRecords, SignOwnerRevisitObserved, SignOwnerThirdTipOpening,
SignOwnerPairQuarter, SignOwnerRightLinks and SignOwnerThirdSelectedQuarter.
They give sufficient facts for later openings or resumed records.
No external file imports them at the reference revision. A search
on 339386afd, 3ca07a879 and fea73fa26 also found no consumer in
the reduction notes of winner_menu_links, matched_records,
revisit_observed, returned_tip_opening, menu_quarters or
returned_selected_quarters. Check this again at the final roots.
In particular if one of these facts becomes the proof of a physical
obligation, retain its whole dependency closure.

Merely lacking a current importer would give false positives.
For example SignMenuRouteKeyedRecipe has no importer here but
CHECKLIST T9 explicitly needs calls_recipe with visit_keyed.
ReaderPhysicalTrial2752 supplies the planned Shot interface.
Neither is included in this cut.

## Exact slice

Each suffix denotes src/ followed by the prefix, suffix and .lean.
The blobs are unchanged from e7a71f21a, 339386afd, 3ca07a879 and
fea73fa26. I also checked the last three for external imports of
these modules in Lean files.

* SignMenu (11 files, 24690 bytes) — CellLink, HalfLinks,
  OpeningLinks, Points, RecordKeep, RecordValue, ReturnedLinks,
  SelectedHalf, TipLinks, TipWord, WinnerLinks.
* SignOwner (22 files, 44822 bytes) — DrawPoints, JoinedPoints,
  LastSibling, MatchedRecords, PairEndpoints, PairQuarter,
  RecordCarry, RecordFirst, RevisitChildren, RevisitObserved,
  RevisitRecords, RightLinks, SecondPoints, SecondRecords,
  ThirdMenuPoints, ThirdPoints, ThirdQuarterInMenu,
  ThirdReturnedPoints, ThirdSelectedQuarter, ThirdTipHalves,
  ThirdTipOpening, ThirdTipWord.

For reproduction take the seven terminal files as S. Build users
from the direct import lines of src/*.lean. Repeatedly insert
any file whose users are nonempty and all in S, until stationary.
Restricting candidates to the two prefixes gives the same result
here. Sum the lengths of original blobs before packaging. Check the
absence of incoming edges again with all Lean files, including
generated roots, implicit packaging imports and any additional
target modules. Exclude the omitted modules from the lake globs
of the submission as well.

The invariant is that every direct importer of a member is in S.
The base case holds by the terminal check. At insertion every
importer of the newly added file already belongs, and the old
inclusions persist. Hence a path from a retained root cannot enter
S, by considering its first edge entering S. Leaving the remaining
imports intact leaves each retained module's transitive environment
unchanged. No hypothetical replacement lemma, altered step count,
or new probability estimate is required.

## Single trade flag

| Direction | Δ μG | Δ B | Δ s | Proof risk |
|---|---:|---:|---:|---|
| spend | 0 | −69512 | −66 | medium |

Book only −24690 B in 3.1.1. The other −44822 B belongs outside
that group and counts only if SignOwner was budgeted. The time
is a rough sensitivity at two seconds per removed standalone
module, 22 and 44 seconds respectively. None of the four sample
jobs in ReaderPhysicalTime2752 supplied a matched observation for
these modules. Use zero timing credit when already bundled.
Take zero additional bytes and seconds for files already omitted
by root reachability. This risk is about future root selection.
Confirm the final manifest and queued build before booking savings.
