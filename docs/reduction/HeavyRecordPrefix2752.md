# A chronological record process from actual prefixes

Fix a code list, a numbering p of its requests by Fin n in processing
order (including all sinks), and the nonempty finite set D of name
vectors realized by its passing pairs. The following implementation
of RetainedContact §4 uses no assumptions on prefixes outside D.

Use states Fin n → Option L, initially all none. At i insert the
chosen label into cell i. The previous request of label l is the
maximum index w strictly below i whose stored label is l, if any.
Return p(w) as the previous source, allowing zero excess for a sink.
No request can be previous for two labels. Mark p(w) with stamp w.
At i+1 the previous request for the label just chosen has stamp i;
for every other label the set of earlier indices is unchanged. Thus
the chronological predicate holds on the entire recursion tree,
including impossible prefixes. This last detail is important because
the predicate quantifies over every possible next label.

Let pre(i,f) agree with f strictly below i and be empty elsewhere.
On the path of f the state at i equals pre(i,f), by induction on i.
Say that a state at i is active if it equals pre(i,f) for some f in D.
Supply an excluded set on active states and a nonnegative exit allowance
per label, together with the deduction and total exit bound of
PrefixRecord. Use zero cost on inactive states or excluded labels.
Otherwise use the full sum of labelBudget, exit allowance and the
edge excess from the previous request when present. Restrict the
edge function to eligible sources, so that the excess is zero outside
the matching relation. PrefixRecord.record_bound proves priced at
every node; its budget inequality is only needed for the specified
fresh, exit and deduction totals.

Consequently the numbering and these pointwise price data construct
a RecordProcess. For an actual vector f in D whose next label is never
excluded, the chronological charge list on one label is precisely the
subsequence at its request indices of these full prefix prices. This
follows by induction on the remaining indices, using the pre update.
One can therefore verify the tape schedules with these explicit
prices while retaining the matching restriction when summing over
all labels. Future names play no role in a positive edge charge.
