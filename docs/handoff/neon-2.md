# Handoff: `neon-2` (`bramcohen/neon-2-reader-456`)

## Done
- **Census refresh (`bramcohen/neon-2-census-0101` @ `b3abbaace5`):**
  - `5,144` steps (`5,018` proof + `126` meas); added `12.8` memory gate (stage 2 pending `memsplit3`) + `12.8.1..12.8.3` (stage 5).
  - Before → After (proof rows): stage 4 `2,279 → 2,251 (-28)`, stage 5 `1,412 → 1,443 (+31)`, stage 6 `604 → 604 (0)`.
- **Full Reader #4–#6 + `MemberTab` + `Uniform2752ReaderInputs2752` on `bramcohen/neon-2-reader-456` (includes `cc78dd50fd` queue-gate fix `e47c24b435`):**
  - **N1 `src/ReaderForwardLeaves2752.lean`**: `refine_mass`, `refine_mass_sigma`, `refineLeaves`, `refineLeavesSigma`, `forwardLeavesOf`, `forwardLeaves`, `forwardLeaves_rep`, `tagInputsOf`, `tagInputs2752`, `tagInputs2752_unit`.
  - **N2 `src/ReaderFocusedFoot2752.lean`**: `focus`, `focusedCalls`, `localNeed`, `local_checked`, `focusedFoot`, `focused_replace`, `focusedFoot_same`, `focusedFreeze_eq`, `queryList_and_eval_eq`, `extra_scan_fixed`.
  - **N3 `src/ReaderKernelMatch2752.lean`**: `decode_kernel`, `match_rows`, `rowBase`, `oldEligible`, `matchedPerm2752`, `matchedTab2752`, `matchedMove2752`.
  - **N4 `src/SignLogInstalledGridTransport2752.lean`**: `swapOverlay`, `overlay_swap_involutive`, `liveCount`, `columnOfCounts`, `prescribed_of_transport`, `room_of_transport`, `matchedRoom2752`.
  - **N5a (40 files, `aabbc35da6`)**: `MemberTab` class in `SignLogInstalledGridBackground2752` + `backgroundTransferWith` in `SignLogInstalledGridScope2752`, threaded through all 18 remaining `.val.2.2.1` core files (incl. `ReaderPhysicalControlReplay2752`, `ReaderInstalledIssued2752`) and 20 downstream caller files (incl. `Uniform2752ReaderAgreeStep2752`).
  - **N5b `src/ReaderInstalledTransport2752.lean`**: `matchedMemberTab2752`, `transportedTuple_eq`, `transported_agree`, `transported_attached`, `transported_expanded`, `transported_background`.
  - **N6 `src/SignLogInstalledGridUsableRecord2752.lean`**: `ticket_pos`, `member_mass_pos`, `Template.usable_record`.
  - **N7 `src/ReaderSourceObservation2752.lean`**: `tape_split_add`, `joinTape`, `tapeSplitEquiv`, `joinTape_tail`, `atomLaw_point`, `observation_count`, `observation_count_le`, `suffix_bill`.
  - **Final assembly `src/Uniform2752ReaderInputs2752.lean`**: discharges `(1) rows` (`1.1.1.9`, `reader_rows` from `b6e722164f`) unconditionally and wires `(4) leaf` (`1.1.1.12`, `TagLeafProjection` + `panels`/`panels_service` from `8b0dacbaa7`), alongside `M1–M5` + `Bridge 1–6` + `N1–N7`, into `LogReader a Q` (`RemainingReaderHypotheses` now contains only `(2)` for `carbon-3` and `(3)` for `carbon-2`).

## In Progress / Next Step
- Reported full `bramcohen/neon-2-reader-456` SHA + probes + remaining-hypotheses list to `primary`; waiting on relay inbox for VM build results or next assignment.

## Open Questions
- None; all new and modified Lean files passed `check_imports.py` and the full forbidden-word scan (comments included).
