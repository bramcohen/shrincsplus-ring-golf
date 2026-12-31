# Second pass on the physical production rows

Conditional paper PASS on both updated proofs. This supersedes the
two holds in NonceLowAudit. The local array comparisons, support
and handoff remain separate inputs. I have not checked these
constructions in Lean.

## 6.2.2.5.1.3 at e4e496421

Checked InteriorEveryDate against PhysicalDate and HistoryProgram
at 5efba78c4, HistoryTrace at 28d1f6740 and blockSrc at 415c12ba0.
The construction works even off supported traces.

* I enumerated all 594 triples of j from 1 to 27, offset limit
  2 or 6 and b from 10 down to 0. Insert both d and d+6 at each
  allowed position before pruning. Local keys were distinct and
  disjoint from carried keys in every case. Equivalently the target
  block of x>0 is (j+1+(x−1)%6)/4, equal to b locally and strictly
  larger for carried keys. Pruning leaves subsets. qaddChange
  updates a key in place or appends it once. First resets the list
  passed backwards. Within one flag a change therefore determines
  its op and W before qadvance. This is the uniqueness needed even
  at zero mix weights.
* For plain and old, mode zero is stored. For local, mode d is
  stored. Old emits d, so carried finds W. The others emit zero
  and flagsAt reads the ordinary vector. On nonzero destinations
  goodEnd prevents address collapse at 11. Parity of the emitted
  flag retrieves the side, independently of the mark. At 10 the
  incoming bit determines m, so clearing the output bit loses
  no distinction between retained summands for this source.
* With A nonnegative by construction, expand side_ratio on U.
  For fixed source, change, outgoing count, mark and side there
  is at most one destination. Deleted terms can be restored in the
  upper sum. Both sides of the uncompressed physical pair are
  nonnegative for every incoming count. Thus poolStep applies with
  w=U, including to an identically zero component. The factor in
  its resulting step is U/scale, so scale_up recovers U exactly.
  Pooling before applying each count's own ratio would need a
  different argument.
* At F the unique block and flag make MixFit equality with both
  getD defaults. For every d use rate d = λ H f (index F c) d.
  The upper comparison in scaled_first is equality by definition
  of the unscaled program. The rate cap includes keys absent from
  alternatives. The steps premise covers every ChangeSource by
  the uniqueness above. All missing ordinary rows and nonzero
  incoming codes at F are inactive. This verifies the universal
  quantifiers of SourceCheck.first and other for the proposed w.

## 6.2.2.5.4.1.5.7.1 at fe0dcb8cb

The layout and selection agree with NonceSlotAudit at 5a58f1166.
I also checked the per-call driver. Independently decoded the
75 pairs of base-six integers in InteriorBandPlan. For width
16·2^k start j at 1 for ordinary and 5−k for triple. At digit d
count 1 plus the number of MENU[d] entries strictly below q.
This gave 9704 cases. Summing 8·(35−j) for each case gives 1589312
ordinary calls after j through 35. The 8·8 late calls per case
give 621056. The 43·8 non-j calls per case give 3338176.

I reran the cited peak case with F.P.rates and F.price and took the
lexicographic maximum outside j. It gave (3681,16,27,4,0,27,15,7).
With the independent counts this reproduced the stated stdout
digest 26c02b7727095103dd9c289bc431baac2c137519c108998935d6c943d9da4698.
I rely on the owner's full scan for global maximality. The proof
needs only the cap, also checked on every nonzero site in the
strict replay. At j the stored value equals 65536, so the weak
inequality over the whole table is important.
