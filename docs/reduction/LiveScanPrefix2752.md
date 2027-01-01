# Startup and transition prefixes for live scan unreadness

RL-08 and CERT.3.2.7.U. Source measured at bundle-0101e
`409e1101055f8503c078dc3295e13122263b7d43`.
All time constants below are instruction counts from the source proof.

Fix the sample `x := ((m,g) : Sample D)`, the keyed tree and mark,
and a live cut `i` at level `j`. All scan predicates, startup calls,
seed reply and step intervals below refer to this same sample.
A cut time counts completed instructions. A call issued by the
instruction at the cut is outside the list through that cut.

## Entry gap from one open ready prefix

In the variables of `SignLogCapMomentUnread2752`, use

```lean
theorem entryGap_of_ready_prefix (T : ℕ) (room : T < CYCLE_LIMIT)
    (openAt : runOpen sub sk ((m, g) : Sample D) T)
    (ready : rdy sk top m tree0 mark0 g 0 0 (runState sub sk ((m, g) : Sample D) T))
    (tags : ∀ q ∈ callsG sk m g T,
      q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3) :
    EntryGap sk top m tree0 mark0 g
```

For an actual initial cut time `n`, unfold the zero case of
`Cuts.cutAt`. The three premises at `T` witness its existential.
Then `n = Nat.find h ≤ T` by `Nat.find_min'`. Apply
`calls_execute_mono` to the installed image and take its list
inclusion. Every call through `n` then satisfies `tags`.
This route uses an upper bound on the first ready time and therefore
does not need to show that the supplied ready endpoint is the first.

For the physical prefix, `SignLogPhysicalBoot2752.resultOfPhysical`
links the initial entry, top execution, chosen return, indexed boot,
and the stop at the boot PC. At the successful return, pass a
`TracePrefix` through the same composition:
the four entry instructions and the one successful return instruction
are quiet by `enter_quiet` and `leave_quiet`; the top segment needs
`TracePrefix ... topQs` with `unpackWord q.2 0 ≠ 3` for every
`q ∈ topQs`; `SignLogIndexedBootFrame2752.from_choice` already gives
exactly the singleton `[SaltWire.seed (initialState sub .sign input)]`
for its `j + 3619` steps. `LogCap.scan_suffix` adds the 33-step
hash-free resume. Thus the sufficient trace is
`topQs ++ [SaltWire.seed (zM sk m)]`, excluding the instruction at
the newly reached scan-ready PC. Classification of `topQs`, transport
from the stopped interpreter to `callsG` on the exact elapsed prefix,
and ready agreement with the chosen keyed tree and mark are physical
obligations. The current `PhysicalTop` retains an execution and its
state but does not contain this tagged trace. A tagged trace of a
restricted model alone does not prove the tag property of the whole
physical prefix.

## Only earlier transitions enter a live cut

Factor the `StepGap` proposition through `StepAt ... k`. The latter
has the exact former body with `k` fixed:

```lean
def StepAt (k : ℕ) : Prop :=
  ∀ n j n' j', cutsG sk top m tree0 mark0 g k = some (n, j) →
    cutsG sk top m tree0 mark0 g (k + 1) = some (n', j') →
    ∀ q ∈ callsG sk m g n', q ∈ callsG sk m g n ∨ q = SaltWire.seed (zM sk m) ∨
      unpackWord q.2 0 ≠ 3 ∨ q = scanQuery sub sk k ((m, g) : Sample D)
```

The live consumer needs only this theorem:

```lean
theorem hunread_of_prefix_gaps {i : ℕ} {j : Level}
    (hentry : EntryGap sk top m tree0 mark0 g)
    (hstep : ∀ k < i, StepAt sk top m tree0 mark0 g k)
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i
      ((m, g) : Sample D) = some j) :
    scanQuery sub sk i ((m, g) : Sample D) ∉
      callsG sk m g (cutT sk top m tree0 mark0 i g)
```

Induct on the cut index `k ≤ i` while fixing the horizon `i`.
At zero use `hentry`. At a successor `k+1 ≤ i`, apply
`Cuts.cutAt_pred` to obtain the earlier cut. The bound proves
`k < i`, so `hstep k` suffices. An old query remains before the
new cut by `before_mono`. A seed or non-message query is permanent.
The scan query at `k` has the earlier-index witness `k < k+1`.
Use `Cuts.status_some` and `scan_not_before'` at the live cut, as
in the current whole-run proof. The existing `before_cut` and
`hunread_of_gaps` become applications with global `StepGap`,
whose statement is definitionally preserved.

To supply `StepAt k` from a physical trace, use the half-open
slice from (n_k) to (n_{k+1}). The first scan query of the slice
is identified by `LogCap.call`. Split the rest into setup, payment,
and return consequences on the same execution. Each rest query must
be a seed query or have first word other than 3. The witnessed
exact trace split, rather than a bound on the number of calls, is
what combines these pieces into `StepAt k`. Future transitions,
including the terminal path, play no role.

## Live class witness

For a represented live class `c := kap sk top m tree0 mark0 i g`,
`⟨g, rfl, hl⟩` supplies the existential required by `cut_hinv`.
For an arbitrary class with no live witness the weighted terms
vanish. When updating a table to prove the reverse direction,
the live witness transfers to the updated table by `cut_hconst`;
the unread lemma above applies to that table. This does not
assume that update preserves the cut before proving the direction.
