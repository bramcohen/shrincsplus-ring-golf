# Observed openings on the same seeded winner family

Fix the seeded population recipe at ReaderSeededPopulation2752.
Let d₀ be seededOrderedData, with its seededMemberTab, common
signing input and fallback tag b₀. Set
`W = winnerOrdered input d₀ (pinnedReads f) (bank a Q) Q`.
This is the data of winnerSpec on seededPopulation: the available
ordered premise is exactly seeded_population_ordered under pinnedReads.
The winner update uses the same member table and paid family.

## The game is independent of the desk

At a tag b, `gameAt` calls Slot.selected for `slots ... (some b)`.
Slot.selected reads the slot's input in both its strong and wide
branches. The input is `quietScan (seededRecord b).carry`,
as in seeded_slot_input. No desk field enters this expression.
Thus seededGameAt with any pair of desks is definitionally equal at
the same tag. The same is true for seededGame at each row, including
when getD chooses the fixed fallback tag. Consequently choosing the
desk after the sign and word tests does not require taking a fixed
point of the game. The active slot's service still uses the chosen desk.

## The observed opening

The original seeded_ordered_fields proof used reflexivity for the
full symbolic salt word. Its source expression is a writeStart of the
decoded word at its own start. Apply writeNat and start, then rewrite
the modular start value with ZMod.val_natCast. Commuting the product
puts it in the order of Nat.div_add_mod. BitVec.eq_of_toNat_eq gives
the word equality, and starts is the original head by this equality.
The seed and game fields remain definitional.

For each paid index i, let u = i.1 and e = movedRow u.
The game and the start of `d₀.row u` are those of
`seededOrdered_fields`. The winner update changes accepted, the
ordered cache and the reached catalog; it preserves these two signing
coordinates. They therefore supply `ObservedRow W Q seededCopies`.
The alignment from ReaderInstalledSeededCoordinates2752 gives
`MemberAlignment` for the replay record. Apply `tag_opening`,
then rewrite each leaf by `replayRecord_leaf_eq`. The result is
`VisibleOpening` on the original `seededRecord` leaf at every paid
index, with the key, padded tree and opening at the observed head.

This opening is the lookup used by replay and the visible key.
An equation identifying the signing-side digest or actual accepted
receipt lookup with the observed digest would still need its own
premises.

## Conditional assembly on the exact family

Use `gridPaidIndex` and `seededCopies_grid` to identify the paid
copy at an actual tagged point. The same observed opening theorem
supplies its tree, with the same member, tape, head and game.
Using the original `seededRecord`, the alignment required by
`installed_tag_projection` also holds: the replay record has the
same raw coordinate, coins and clean table by `TagRecord.unshift_clean`.
This gives the installed-key and opening supply for projection with
the inhabited paid index from ReaderSeededGridFamily2752.
The remaining inputs to this constructor are the common response
match and rowTest on those copies.
