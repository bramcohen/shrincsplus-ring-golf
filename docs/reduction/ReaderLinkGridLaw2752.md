# Destination fibres for table traces

Fix a finite domain D. A profile maps the full destination table
to a finite record e. Each record specifies a subset F(e) of D,
all of whose queries have treeKind. The stability premise is
one-sided. From any table f in record e, every g agreeing outside
F(e) has the same record. F may therefore depend on the record.

With the seed and raw coefficients fixed, replacing the F(e)
coordinates before install changes exactly those coordinates after
install. At a coefficient query the same coefficient is written
both times. At other queries install is the identity. A tree query
cannot be a coefficient request since the latter has byte one and
Physical.class_cell gives byte zero or four.

For each e count tables with this record and a specified F(e)
tuple. Use PM.flat on the inclusion of F(e) into D, with predicate
that the installed table has record e. The preceding commutation
and the stability premise give the replacement closure, and the
tuple read after installation equals the original tuple.

PM.completed_equal transports the resulting equal counts to
all selector and copy coordinates for a fixed basis point. Sum
over basis points and use the supplied index equivalence. By
PM.weighted the sum of any rational tuple test on the resulting
fibre is its unrestricted tuple sum times the zero-tuple
multiplicity. This holds also for empty fibres. The profile
may include the basis point itself.

Now take a TableTrace and Records per e. On each fibre apply
table_bound to the test ind bad. Apply the same identity with
constant one to convert multiplicity times table cardinality
to the actual fibre size. Sum over e by sum_fiberwise. Thus
the completed grid has the required 6 N floorQ² bound, with
no probabilistic assumption on the auxiliary service suffix.
Identifying a stable profile for a particular installed source
and deriving the trace from its history remain separate tasks.
