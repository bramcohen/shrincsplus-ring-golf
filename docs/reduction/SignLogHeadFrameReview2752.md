# Review of the saved-word frame

SignLogHeadFrame2752 at 58374b2461 works against 3015b148f. I checked
the local facts at the points where the witnesses are constructed.
The line count is an estimate. This review covers the search only.

## Separation

The exclusive frame limit is 0x92000 + 64·1984 = 0xb1000. At index
1983 the offset-24 word begins at 0xb0fd8. All three saved words are
aligned and inside the proposed interval, whose last allowed word is
0xbfff8. A bare base 0xb1fe8 places the same offset at 0xb2000, so
the PC alone cannot justify separation. Use Here.active.2 together
with count_le, addr_lt and frame_off. list_span at the active index
gives a record base at least 0xc0000. Consequently every allowed q
has q+8 at or below the array start in natural arithmetic.

## Witnesses to retain

* Compose visit and join_regs by memory equality in seek_rule_regs.
  The tip arm needs only visit and the full jump preserves memory.
  The two resume paths have kp.mem before their respective scans.
* RowAt.run_det has keep before the outcome split. RootAt.run has
  keep on advance after rewriting sa and on hit after aligning the
  store. Each exception is the offset-24 word above.
* Both keepAt lemmas ask for q at least 0x2060, distinct from the
  frame base, outside the new slot and different from each possible
  twin flag. Use the lower alternative for the slot and the array
  lower bound for every flag, even for i=0. Supply the actual length
  equality at Stored or TipExit before erasing it.
* For run_root apply MatchAt.keepAt to e.st with length equality rfl
  for the first endpoint u. Appended.lay.dlo gives d ≥ base+28, so
  Appended.kd' applies on its left alternative at the aligned q.
  Compose t[q]=u[q] with u[q]=s[q]. For run_miss use the final keep
  from root_miss and rewrite by slotN. No claim that the unused
  record itself is unchanged is necessary.

## Composition

Define the frame at or before RuleSeek so SeekRegs can import it.
Update det_of as well as the seven deterministic rules. Check tuple
destructuring in Traverse, RuleResume and RootRow in addition to
SearchDet. Alternatively keep the old signatures as projections.
Use RealS c t paired with HeadFrame start t in the framed DetPhases.
Its rule applies head_step at t, composing the incoming frame with
the returned one at the same endpoint and length. At entry the
extra proof is reflexivity. The trail induction generalizes c, since
the recursive call is at succ c. At the first stop apply stopped_out
to the RealS projection and retain the other projection. This yields
the requested search_det_head without a uniqueness assertion about
machine states, and frame erasure gives the old rule for detPhases.
