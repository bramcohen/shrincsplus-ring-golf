# Transfer a quote exactly on a trace

Base a19b13aab8. Work in InteriorFold.Joint.History. A quote on one
trace only sees the chosen endpoint on that trace. In particular
the menu may use the entering flag and count. This resolves the
apparent dependence of the choice of endpoint on the draw in
6.2.2.1 and 6.2.2.6.8.2.

```lean
variable {k : Fin 3} {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (pick : Program.Trace State 11 → ℕ)

def traceMenu (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (pick : Program.Trace State 11 → ℕ)
    (a : Bucket q) (r : Ticket) : ℕ :=
  pick (trace c ((varyingSource k q lo hi (fun _ _ => 0)).family.data a r).base)

theorem traceMass (u : Program.Trace State 11)
    (x : Desc k q) (hx : trace c x = u) (a : Bucket q) (r : Ticket) :
    (varyingSource k q lo hi (traceMenu k q lo hi c pick)).family.mass x a r =
      (fromTickets k q lo hi (menuAt q (pick u))).family.mass x a r
```

If the default base has trace u, both recipes use precisely the
same menu at this draw. Their data agree by substitution, as do
their event predicates. Otherwise both masses vanish. Indeed,
nonzero mass on either side gives equality of the trace of x and
the trace of its base by support_fields. The base is definitionally
unchanged on both sides. This proves both directions of support
transfer without any assumption on the stopping choices.

The set members is independent of the family by reduction of
Family.toPaths. Its second filter gives hx. Therefore the two
splitDraw functions agree for every code, pair function, word
and external label. First compare the nonzero filters pointwise
on members, then compare the summands on the filtered set.
Transport only the TokenSlice argument along this function
equality. All other data of the quote are literally the same.

```lean
theorem quoteTrace {u : Program.Trace State 11}
    {g : ℕ → ℚ} {w : ℕ → State → State → ℚ}
    {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    (d : Quoted (fromTickets k q lo hi (menuAt q (pick u))) c u g w B) :
    Quoted (varyingSource k q lo hi (traceMenu k q lo hi c pick)) c u g w B
```

Quoted is a structure in Type. The displayed signature describes
a data constructor, so the implementation must use def, or state
the theorem with Nonempty around the conclusion. The latter
suffices for SourceCheck.slices.

## Selecting from the uncompressed front

```lean
def pickFront (b : Fin 12) (front : Fin 8 → Front) (cap : ℕ)
    (endpoint : ℕ → ℕ) (u : Program.Trace State 11) :=
  let s := vert u.1 u.2 b
  endpoint ((front s.2.1).rate s.2.2.1.val cap)
```

By trace_vertex, applying this selector to trace c x gives the
endpoint for flag x b.val and the actual blockCenters b, before
compression. Use b = c.date / 4. On triples the constant zero
selector is also allowed. At fixed E,L,cap,n put R equal to
max (E−n) (L−(n−cap)) with natural subtraction. For a rank i,
both early and late residuals are bounded by v−i whenever R ≤ v,
by monotonicity of truncated subtraction. Multiplication over a
fixed list preserves the inequality. The only needed endpoint
property in this comparison is R ≤ v. Comparing the optimized
stopping rules at two different rates would be unjustified.
