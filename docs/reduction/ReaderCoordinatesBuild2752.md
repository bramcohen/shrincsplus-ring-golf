# Shared coordinates and column law build list

Use one tools/build.py invocation per row on g6elm/coordinates-green
at `0fb8155f8ad4e210714910c5cf2784838ff722e7`. Each entry gives a module
followed by a declaration to look for in that module. Pass only the
module names to the builder. This list uses the audited declarations
where the checklist still has placeholder names.

| Unit | Modules and selected declarations |
| --- | --- |
| R.13.2.2.u1 | `Uniform2752CertificateReader.installedFresh_same` `ReaderPosteriorCount2752.forward_old_base_card` `Uniform2752NonceInstalledPosterior.seed_count` |
| R.13.2.2.u2 | `ReaderPosteriorPaid2752.paidDecisions_spliceMsg` `ReaderPosteriorTables2752.cleanTab_spliceMsg` `Uniform2752NonceInstalledPosterior.normalizedCarry_splice` `ReaderInstalledSeedTags2752.targetDecoder_splice` |
| R.13.2.2.u3 | `ReaderPosteriorWeights2752.posteriorWt_observation_mass` `ReaderInstalledSeedMass2752.seed_mass` `ReaderInstalledSeedEvent2752.seed_output_event_fraction` |
| R.13.2.2.u4 | `ReaderInstalledSeedProbability2752.row_event_probability_of_slot` |
| R.13.2.2.u5 | `ReaderInstalledSeedTags2752.tagData_observed_word` `ReaderInstalledSeedCount2752.seeded_active_count` |
| R.13.2.2.u6 | `ReaderInstalledSeedPanels2752.seeded_record_alignment` |
| R.13.2.2.u7 | `ReaderSeededPopulation2752.seeded_winner_usable_tag` `ReaderSeededSharedPopulation2752.seededShared_gridTag` |
| R.14.1.u1 | `ReaderColumnMaskOnly2752.mask_fields` |
| R.14.1.u2 | `ReaderColumnMaskOnly2752.orderedMaskColumnLaw` `Uniform2752NonceInstalledWinner.installedOrderedRoomOfMaskFields` `ReaderMenuMaskStable2752.columnLaw_of_fiber_shift` |
| R.14.1.u3 | `Uniform2752NoncePinnedRoom.pinData` `Uniform2752NonceInstalledWinner.installedPinnedRoom` |
| R.14.1.u4 | `Uniform2752NonceInstalledWinner.installedPopulation` `ReaderConcretePopulation2752.back_phys_and_readout` `Uniform2752NonceWinnerSpec.winnerSpec_data` |
| R.14.1.u5 | `Uniform2752NoncePosteriorMatched.freshAtMember_head` `ReaderSeededPopulation2752.seeded_ordered_fields` |
| R.14.1.u6 | `ReaderSeededPopulation2752.seeded_population_ordered` `ReaderSeededPaidCoordinates2752.seededSharedRoom` `ReaderSeededSharedPopulation2752.seededShared_row_fields` |

## Source check

The source audit used `e10d6bbd35f734f994aa23237de42f044e8fbfa6`.
The integration branch merges that revision into green base
`b6b8a0fe578f521b0071a2a50d102f995af4a965` and resolves names and
implicit arguments at the reader interfaces. The signing digest takes
its menu explicitly and unfolds before rewriting its accepted set.

Run `python3 tools/replay_notes.py reader_coordinates_build_2752`
with both revisions available in Git. The script reader_coordinates_build_2752.py checks the selected
declaration names and kinds at both revisions and registration in
the integrated lakefile. It does not test proof elaboration or prove
that the declarations have identical types.

The shared build must check each unit. The transfer still depends on
the specified inputs, including the installed room and completeness
conditions. Source agreement alone does not discharge those gaps.

Measured by the replay, the 13 units use 22 distinct modules with
30 selected declarations. Each module appears once in the Uniform2754
library's globs.
