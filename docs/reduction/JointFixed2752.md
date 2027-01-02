# Exact joint field from fixed-menu physical estimates

Work in InteriorFold.Joint.History with the preceding Dated definitions.
Use a supply s of matrix operations. At a selected case c put
a = s k q c (previous k q c), p = Dated.inputs k q c a. Define
firstAt c hc : Fin 11 by c.2.2 / 4. Its bound follows from the
date restriction c.2.2 < 28.

```lean
def fixedLive (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (pick : Trace11 → ℕ) (t : Trace11) :=
  supported (fromTickets k q lo hi (menuAt q (pick t))).family c t

def FixedChecks (s : Dated.Supply) : Prop :=
  ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
    ∀ c : Case, ∀ hc : c ∈ cases selected k q,
      (∃ a r, caseMass k q lo hi c a r ≠ 0) →
        Nonempty (FixedCase s k q lo hi c hc)

theorem liveOfFixed {s : Dated.Supply} (check : FixedChecks s) :
    LiveChecks (Dated.kernel s)

theorem scheduleOfFixed {s : Dated.Supply} (check : FixedChecks s)
    (tests : BookTests (Dated.kernel s)) : Sound bookKernel pooled

theorem jointOfFixed {s : Dated.Supply} (check : FixedChecks s)
    (tests : BookTests (Dated.kernel s)) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
```

FixedCase contains pick, guard rate, w, mixing table and nonempty
physical requirement sets. It requires the two canonical terminal
identities, nonnegative guard rates, successful firstTerms at the
first block and crossed raw bounds for all matrix operations. For
each fixedLive trace require a Quoted witness at its own constant
menu, nonnegative w at its vertices, and a PhysicalDate there for
the program scaled at firstAt. These are the remaining physical
estimates. The program is priced by the envelope and quote of its
own supplied requirements and table.

Select the varying source by traceMenu at this case. Its live traces
are exactly fixedLive by traceSupported. Restrict the transition rows
to these vertices. Apply restrictPos, restrictDates and restrictQuote
followed by quoteTrace. Independently use Dated.ends, entryPaid and
mixPaid on the supplied matrix data. Dated.receipt supplies the
recurrence inequality and the kernel identity. These are all fields
of SourceCheck, with no further numerical test on an individual case.
Live cases and BookTests now give the requested schedule by
pooledOfLive. Apply joint_of_kernel with the unconditional pooled
positivity and dominance proofs and bookCertified.

This is an interface reduction. No fixed-case physical witness or
numerical kernel test is assumed to have been checked.
