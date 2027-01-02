# Read the same reference leaf at both actual builders

W21.152 completes the builder comparison of NonceBuilder2752 and
the selected leaf extraction of NonceUpperMarks2752 on 5814df104.
Use the following supplier statement.

~~~lean
theorem builderAcross {l : Layer} {s t u v : MachineState}
    {h g H : Hash} {qs rs : List Query} {r : RawTable} {sk tk : SecretKey}
    (a : Builder h l s t qs) (b : Builder g l u v rs)
    (sa : seedWords s = seed128 sk) (sb : seedWords u = seed128 tk)
    (tree : s.getReg .x11 = u.getReg .x11)
    (bound : (s.getReg .x11).toNat < treesL (LowerLeaf.layer l))
    (co : CoeffAt sk r h) (co' : CoeffAt tk r g)
    (ha : Scheduled r H h) (hb : Scheduled r H g) :
    ∀ f, f < leaves l → ∀ k, k < 9 →
      t.getMem (source f k) = v.getMem (source f k)
~~~

Fix a valid leaf f. At a ResultLeaf with group f/12 and position
f%12 apply traceAt. Its entry memory transports AtLeaf.values
and the tree at 0x2008. Use leaf_entry at x4 and the supplied
offset at x27 to form InputsAt with no preceding endpoints.
Use physicalCoefficients, leafListed and BuilderReplay.via.
The three layer cases identify leaves with htN and chains with
chainsL. The resulting list of lists is the evaluation of leafL
at the reference coefficients, tree and leaf, independent of the
physical seed. For every chain we now have EndRead immediately
before dispatch. When difference is zero, move the specific marks
through output.outside by mark_nat and the buffer lower bound.

Take the two leaves from Builder.sourceResult. Rewrite each seed
with its own equation and the second tree with the first. For
k < 9 the two output.words equations and source_off identify the
same endpoint plain l + 6 + k/3 at one of the three offsets.
The two EndRead statements have identical nodes, giving the claim
by low, middle or high.

For a selected leaf take the particular ResultLeaf in Builder.marks
via the origin and visit, with All.selected proving difference zero.
Use the same reference list and the retained frame on remaining leaves
to transport each MarkRead at slot l d j to the final builder state,
for d < chains l and j ≤ rounds l. This also covers j = rounds l.
