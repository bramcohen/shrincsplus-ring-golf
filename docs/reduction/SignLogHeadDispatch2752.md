# Indexed dispatch on the capped image

The words between clear and the link loop are two independent subroutines.
The checks in `scripts/SignLogHeadDispatch2752.py` replay every one-byte
label for both depths. The Lean statements require valid loads and the
indicated chain at the selected address. They leave record layout and
the preservation of the tail under the cursor store to the caller.

* `SignLogHeadEntry2752` reads the parent into x9. A deeper append
  takes four steps and returns with START in x16. At the root's child,
  LIMIT plus four times x16 selects a head. Seven steps reach the
  [bounded append walk](SignLogHeadAppend2752.md). Its outcome is
  relative to `loaded s`, which accounts for x9. The total is at most
  2,567 ordinary instructions from 0x3c54, excluding the calling jump.
* `SignLogHeadScan2752` loads the supplier label and returns in three
  steps on a deeper scan. At the root, a zero cursor selects LIMIT
  plus four times the label. Otherwise the cursor already addresses
  the next link. The two paths take seven and four steps to 0x3c38.
* `SignLogHeadPartner2752` reads the selected link. A zero advances
  at return offset 48 with unchanged memory. A nonzero record p writes
  p + 28 to CUR, presents p + 32 in x16 and returns at offset 20.
  This suffix takes three or six ordinary instructions, so the whole
  scan from 0x3c18 takes at most thirteen. The tail in `found` refers
  to the pre-store memory.
