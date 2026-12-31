# Stop the log heap miss before appending

In Alias29.U2752.LogHeap.Logical with the variables and opens of
SignLogHeapMissEnd2752 at 095bc72ed, replace the two statements by

```lean
theorem miss_end (h : Hash) (pc : t.pc = LogHeads.missPC l) (ctrl : t.getReg .x3 = 0xb2000)
    (ra : t.getMem 0xb2000 = resultPC l) :
    ∃ z, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) t z 7 ∧ TracePrefix h (SignerLog.Scan.TargetStages.stop l) t z 7 [] ∧
      Endpoint SignerLog.image (SignerLog.Scan.TargetStages.stop l) z ∧ z.pc = SignerLog.Scan.TargetStages.missPC l ∧
      z.getReg .x2 = t.getReg .x2

theorem miss_complete {n : ℕ} {qs : List Query} (pre : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t n)
    (tr : TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t n qs) (pc : t.pc = LogHeads.missPC l)
    (ctrl : t.getReg .x3 = 0xb2000) (ra : t.getMem 0xb2000 = resultPC l) :
    ∃ z, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s z (n + 7) ∧ TracePrefix h (SignerLog.Scan.TargetStages.stop l) s z (n + 7) qs ∧
      Endpoint SignerLog.image (SignerLog.Scan.TargetStages.stop l) z ∧ z.pc = SignerLog.Scan.TargetStages.missPC l
```

The concrete counterexample to the old label equality is l = .ht0.
SignerLog.Scan.lowerRow selects Refusal.Row.ht0. Its failure is
0x8cd8 by SignLogRefusal2752, as is TargetStages.missPC in
SignLogSegments2752. Attached.missPC in SignAttachedResult gives
0x1450 instead. The latter is retry after the append under the
additional hypotheses of inv_branch in SignLogAppend2752. Using
that continuation as part of the seven-step prefix would cross
the stop and change memory. At ht1 and ht2 both label functions
agree, giving 0x143c and 0x142c respectively.

Keep the starting LogHeads.missPC and the supplied return word.
Compose the three steps of Offers.miss with the four steps of
Row.stopped_zero_trace, transporting the test by cases on l.
Now zpc.trans (by cases l <;> rfl) proves the local equality
to SignerLog.Scan.TargetStages.missPC. It supplies the middle
disjunct of stop. Both request lists are empty and the stack
register equalities compose. Prefixing with the supplied run
adds seven and appends the empty list. Public miss_unique discards
both endpoint label equalities, so end_unique and cancellation
of seven prove its existing conclusion unchanged. The stated
miss_end exports the stack register equality only. Remove the
additional memory claim from its summary unless separately proved.
